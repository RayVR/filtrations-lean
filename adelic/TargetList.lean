import TargetDefect
import LocalBarycenter

/-!
# How many representatives are necessary?

A choice of k targets of height zero can depend on
the places and depths. Even an assignment chosen
separately at each place obeys the same bound.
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

theorem list_defect {ι : Type*} [Fintype ι] (s : Finset V) (t : V → ℝ≥0)
    (c : V → ι) {u : ι → X} {y : X} {a : ℝ}
    (hz : ∀ j, HeightLE (u j) 0) (hy : HeightLE y a) :
    weight s t * dist y (P₀ y) ^ 2 ≤ (∑ v ∈ s, gap(v,t v,u (c v),y)) +
      2 * ‖P₀ y‖ * Real.sqrt (2 * Fintype.card ι * weight s t * a) + 2 * Fintype.card ι * a := by
  classical
  let S := fun j => s.filter (fun v => c v = j)
  have ha : 0 ≤ a := by simpa using (lipschitzHeight_nonneg.trans (hy 0))
  have each (j : ι) : weight (S j) t * dist y (P₀ y) ^ 2 ≤
      (∑ v ∈ S j, gap(v,t v,u (c v),y)) + 2 * ‖P₀ y‖ *
      Real.sqrt (2 * weight (S j) t * a) + 2 * a := by
    refine (target_lower_bound (S j) t (hz j) hy).trans_eq ?_
    rw [add_left_inj,add_left_inj]
    exact sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]
  have b := sum_le_sum (s := univ) (fun j _ => each j)
  have sumW : (∑ j, weight (S j) t) = weight s t :=
    sum_fiberwise s c (fun v => v.normalizedLogNorm * t v)
  rw [← sum_mul,sumW,sum_add_distrib,sum_add_distrib,← Finset.mul_sum,sum_const,
    card_univ,nsmul_eq_mul] at b
  have bind : (∑ j, ∑ v ∈ S j, gap(v,t v,u (c v),y)) = ∑ v ∈ s, gap(v,t v,u (c v),y) :=
    sum_fiberwise s c _
  rw [bind] at b
  exact b.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (group_root_bound s t c ha) (mul_nonneg zero_le_two (CatZeroCone.norm_nonneg _))))
      (le_of_eq (by ring)))

theorem reverse_list_defect {ι : Type*} [Fintype ι] (s : Finset V) (t : V → ℝ≥0)
    (c : V → ι) {u : ι → X} {y : X} {a : ℝ}
    (hz : ∀ j, HeightLE (u j) 0) (hy : HeightLE y a) :
    (∑ v ∈ s, v.normalizedLogNorm * t v * dist y (u (c v)) ^ 2) ≤
      (∑ v ∈ s, gap(v,t v,y,u (c v))) + 2 * Fintype.card ι * a := by
  classical
  let S := fun j => s.filter (fun v => c v = j)
  have each (j : ι) :
      (∑ v ∈ S j, v.normalizedLogNorm * t v * dist y (u (c v)) ^ 2) ≤
      (∑ v ∈ S j, gap(v,t v,y,u (c v))) + 2 * a := by
    have law := reverse_target_lower_bound (S j) t (hz j) hy
    rw [weight,sum_mul] at law
    refine le_trans (le_of_eq (sum_congr rfl fun v hv => ?_)) (law.trans_eq ?_)
    · rw [(mem_filter.mp hv).2]
    rw [add_left_inj]
    exact sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]
  rw [← sum_fiberwise s c (fun v => v.normalizedLogNorm * t v * dist y (u (c v)) ^ 2),
    ← sum_fiberwise s c (fun v => gap(v,t v,y,u (c v)))]
  have b := sum_le_sum (s := univ) (fun j _ => each j)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at b
  exact b.trans_eq (by rw [add_right_inj]; ring)

theorem exact_list_cost {ι : Type*} [Fintype ι] (s : Finset V) (t : V → ℝ≥0)
    (c : V → ι) {u : ι → X} {y : X} {a : ℝ}
    (hz : ∀ j, HeightLE (u j) 0) (hy : HeightLE y a)
    (same : ∀ v ∈ s, v.pairing.SamePairing (t v • y) (t v • u (c v))) :
    weight s t * dist y (P₀ y) ^ 2 ≤ 2 * Fintype.card ι * a := by
  have low : weight s t * dist y (P₀ y) ^ 2 ≤
      ∑ v ∈ s, v.normalizedLogNorm * t v * dist y (u (c v)) ^ 2 := by
    rw [weight,sum_mul]
    refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_
      (mul_nonneg v.normalizedLogNorm_pos.le (t v).coe_nonneg)
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (zero_pythagoras _ (hz _))
  have zero : (∑ v ∈ s, gap(v,t v,y,u (c v))) = 0 := by
    apply sum_eq_zero
    intro v hv
    rw [← same v hv y,self_ray]
    by_cases empty : t v = 0
    · simp [empty]
    have eq := same_norm (same v hv)
    rw [CatZeroCone.norm_smul,CatZeroCone.norm_smul,mul_pow,mul_pow] at eq
    have ht : (t v : ℝ) ≠ 0 := by exact_mod_cast empty
    rw [mul_left_cancel₀ (pow_ne_zero 2 ht) eq]
    ring
  have cost := reverse_list_defect s t c hz hy
  rw [zero,zero_add] at cost
  exact low.trans cost

end JetGeometry
