import TargetList

/-!
# Stability under a change of the common input

The candidate targets need no norm bound. Their
weighted defects already control their squared norms.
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

theorem target_size (v : V) (r : ℝ≥0) (z y : X) :
    v.normalizedLogNorm * r * ‖z‖ ^ 2 ≤
      2 * gap(v,r,z,y) + 2 * (v.normalizedLogNorm * r) * ‖y‖ ^ 2 := by
  have b := (le_abs_self _).trans (v.pairing.abs_pair_le z (r • y))
  rw [one_mul,CatZeroCone.norm_smul] at b
  have e := sq_nonneg (‖z‖ - 2 * ‖y‖)
  linarith only [mul_le_mul_of_nonneg_left b v.normalizedLogNorm_pos.le,
    mul_nonneg (mul_nonneg v.normalizedLogNorm_pos.le r.coe_nonneg) e]

theorem defect_change (v : V) (r : ℝ≥0) (z y u : X) :
    gap(v,r,z,u) ≤ (1 + 2 * dist y u) * gap(v,r,z,y) +
      v.normalizedLogNorm * r * (dist y u * (‖y‖ + ‖u‖ + 1 + 2 * ‖y‖ ^ 2)) := by
  have b := v.pairing.pair_sub_pair_le_mul_dist_right z (r • y) (r • u)
  rw [one_mul,dist_smul_smul] at b
  have near : ‖u‖ ≤ ‖y‖ + dist y u := by
    rw [CatZeroCone.norm_def,CatZeroCone.norm_def,add_comm,dist_comm y u]
    exact dist_triangle u y 0
  have w := mul_nonneg v.normalizedLogNorm_pos.le r.coe_nonneg
  have change := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right near (add_nonneg (CatZeroCone.norm_nonneg u)
      (CatZeroCone.norm_nonneg y))) w
  have size := mul_le_mul_of_nonneg_right (target_size v r z y)
    (dist_nonneg (x := y) (y := u))
  have young := mul_nonneg (mul_nonneg w (dist_nonneg (x := y) (y := u)))
    (sq_nonneg (‖z‖ - 1))
  linarith only [change,size,young,mul_le_mul_of_nonneg_left b v.normalizedLogNorm_pos.le]

theorem list_comparison {ι : Type*} [Fintype ι] {s : Finset V} {t : V → ℝ≥0}
    (pos : 0 < weight s t) (c : V → ι) {z : ι → X} (hz : ∀ j, HeightLE (z j) 0)
    (y : X) {u : X} {a : ℝ} (hu : HeightLE u a) :
    dist u (P₀ u) ^ 2 ≤
      (1 + 2 * dist y u) * ((∑ v ∈ s, gap(v,t v,z (c v),y)) / weight s t) +
      dist y u * (‖y‖ + ‖u‖ + 1 + 2 * ‖y‖ ^ 2) +
      2 * ‖P₀ u‖ * Real.sqrt (2 * a * ((Fintype.card ι:ℝ) / weight s t)) +
      2 * a * ((Fintype.card ι:ℝ) / weight s t) := by
  let w := weight s t
  let k := (Fintype.card ι:ℝ)
  have bound := list_defect s t c hz hu
  have move := sum_le_sum (s := s) (fun v _ => defect_change v (t v) (z (c v)) y u)
  rw [sum_add_distrib,← Finset.mul_sum,← sum_mul] at move
  have root : Real.sqrt (2 * k * w * a) = w * Real.sqrt (2 * a * (k / w)) := by
    have pw : 0 < w := pos
    calc
      _ = Real.sqrt (w ^ 2 * (2 * a * (k / w))) := by
        congr 1
        field_simp
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq pw.le]
  apply le_of_mul_le_mul_left _ pos
  change weight s t * dist u (P₀ u) ^ 2 ≤ _ + 2 * ‖P₀ u‖ * Real.sqrt (2 * k * w * a) +
    2 * k * a at bound
  rw [root] at bound
  refine bound.trans ((add_le_add (add_le_add move le_rfl) le_rfl).trans_eq ?_)
  change (1 + 2 * dist y u) * _ + w * _ + _ + _ = _
  unfold w k
  field_simp

theorem single_target_upper (s : Finset V) (t : V → ℝ≥0) (y : X) :
    (∑ v ∈ s, gap(v,t v,P₀ y,y)) ≤ weight s t * dist y (P₀ y) ^ 2 := by
  rw [weight,sum_mul,dist_comm y]
  refine sum_le_sum fun v _ => ?_
  rw [← contact_expansion]
  exact le_add_of_nonneg_right (mul_nonneg zero_le_two (contact_nonneg ..))

end JetGeometry
