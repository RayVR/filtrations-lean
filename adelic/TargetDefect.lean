import RetractionDistance

/-!
# Approximation with a finite list of targets

The weighted defect is asymmetric. A test of height zero
in the second argument gives a bound linear in the size
of the list. With the test in the first argument, the
bound also has a square root term.
-/

noncomputable section
open Discrete NumberField IsDedekindDomain CatZeroCone FiltrationCone ModP PartitionProfile
  CatZeroCone.Ultralimit Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open HeightGeometry EntropyCone Function LatticeBox DigitProfile
local notation "V" => (HeightOneSpectrum (𝓞 F))
local notation "U" => (hyperfilter ℕ)
local notation "K₀" => (Set.ofPred (fun z : X => HeightLE z 0))
local notation "R₀" v:max t:max y:max =>
  gradientOn K₀ (fun z => BusemannPairing.pair (HeightOneSpectrum.pairing v) z (t • y) / ((t : ℝ≥0) : ℝ))
local notation "P₀" y:max => gradientOn K₀ (fun z => ⟪y,z⟫)
open Finset
local notation "gap(" v "," r "," z "," y ")" =>
  (HeightOneSpectrum.normalizedLogNorm v *
    (((r : ℝ≥0) : ℝ) * (‖z‖ ^ 2 + ‖y‖ ^ 2) -
      2 * BusemannPairing.pair (HeightOneSpectrum.pairing v) z (r • y)))

theorem contact_expansion (v : V) (r : ℝ≥0) (z y : X) :
    gap(v,r,z,y) + 2 * contact v z y r = v.normalizedLogNorm * r * dist z y ^ 2 := by
  rw [contact,CatZeroCone.inner_smul_right,dist_sq_eq]
  ring

theorem target_lower_bound (s : Finset V) (t : V → ℝ≥0) {z y : X} {a : ℝ}
    (hz : HeightLE z 0) (hy : HeightLE y a) :
    weight s t * dist y (P₀ y) ^ 2 ≤
      (∑ v ∈ s, gap(v,t v,z,y)) + 2 * ‖P₀ y‖ * Real.sqrt (2 * weight s t * a) + 2 * a := by
  let p := P₀ y
  let w := weight s t
  have hw : 0 ≤ w := weight_nonneg s t
  have ha : 0 ≤ a := by simpa using (lipschitzHeight_nonneg.trans (hy 0))
  have total : (∑ v ∈ s, gap(v,t v,z,y)) + 2 * ∑ v ∈ s, contact v z y (t v) =
      w * dist y z ^ 2 := by
    rw [dist_comm y z,Finset.mul_sum,← sum_add_distrib]
    simp only [w,weight,sum_mul,contact_expansion]
  have control : (∑ v ∈ s, contact v z y (t v)) ≤
      (‖p‖ + dist p z) * Real.sqrt (2 * w * a) := by
    have less : ‖z‖ ≤ ‖p‖ + dist p z := by
      rw [CatZeroCone.norm_def,CatZeroCone.norm_def,add_comm,dist_comm p]
      exact dist_triangle z p 0
    have h := contact_budget s t hz hy
    rw [zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_right less (Real.sqrt_nonneg _))
  have young : 2 * dist p z * Real.sqrt (2 * w * a) ≤ w * dist p z ^ 2 + 2 * a := by
    have sq := two_mul_le_add_sq (Real.sqrt w * dist p z) (Real.sqrt (2 * a))
    rw [mul_pow,Real.sq_sqrt hw,Real.sq_sqrt (by positivity)] at sq
    rw [show 2 * w * a = w * (2 * a) by ring,Real.sqrt_mul hw]
    linarith only [sq]
  have step := mul_le_mul_of_nonneg_left (zero_pythagoras y hz) hw
  change w * dist y p ^ 2 ≤ _ + 2 * ‖p‖ * Real.sqrt (2 * w * a) + 2 * a
  unfold p at *
  linarith only [total,control,young,step]

theorem reverse_target_lower_bound (s : Finset V) (t : V → ℝ≥0) {z y : X} {a : ℝ}
    (hz : HeightLE z 0) (hy : HeightLE y a) :
    weight s t * dist y z ^ 2 ≤ (∑ v ∈ s, gap(v,t v,y,z)) + 2 * a := by
  have h : (∑ v ∈ s, contact v y z (t v)) ≤ a := by simpa using contact_budget s t hy hz
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl (mul_le_mul_of_nonneg_left h zero_le_two))
  rw [Finset.mul_sum,← sum_add_distrib,weight,sum_mul]
  exact sum_congr rfl fun v _ => (contact_expansion v (t v) y z).symm

theorem group_root_bound {ι : Type*} [Fintype ι] (s : Finset V) (t : V → ℝ≥0)
    (c : V → ι) [DecidableEq ι] {a : ℝ} (ha : 0 ≤ a) :
    (∑ j, Real.sqrt (2 * weight (s.filter fun v => c v = j) t * a)) ≤
      Real.sqrt (2 * Fintype.card ι * weight s t * a) := by
  let w (j : ι) := weight (s.filter fun v => c v = j) t
  have sumW : (∑ j, w j) = weight s t := sum_fiberwise s c (fun v => v.normalizedLogNorm * t v)
  have law := sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ))
    (fun j => Real.sqrt (2 * w j * a))
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at law
  have eq : (∑ j, Real.sqrt (2 * w j * a) ^ 2) = 2 * weight s t * a := by
    rw [← sumW,Finset.mul_sum,sum_mul]
    refine sum_congr rfl fun j _ => Real.sq_sqrt ?_
    exact mul_nonneg (mul_nonneg zero_le_two (weight_nonneg _ _)) ha
  rw [eq] at law
  apply Real.le_sqrt_of_sq_le
  exact law.trans_eq (by ring)

end JetGeometry
