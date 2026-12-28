import Height

/-!
# A sharp estimate for the Lipschitz height

If two rays have the same local action at depth t, a
reference of height zero gives a separating inequality.
Reshetnyak's inequality gives the Lipschitz constant of
the difference of inner products. When the midpoint has
height zero, it gives the matching upper bound.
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

theorem period_separation (v : V) {x y z : X} (hx : HeightLE x 0)
    {t : ℝ≥0} (same : v.pairing.SamePairing (t • y) (t • x))
    {c : ℝ} (hz : HeightLE z c) :
    (v.normalizedLogNorm * t) * (⟪z,y⟫ - ⟪z,x⟫) ≤ c := by
  have bound : contact v z x t ≤ c := by
    simpa using contact_budget {v} (fun _ => t) hz hx
  rw [contact,← same,CatZeroCone.inner_smul_right] at bound
  have low := v.pairing.inner_le_pairing z (t • y)
  rw [CatZeroCone.inner_smul_right] at low
  linarith only [bound,mul_le_mul_of_nonneg_left low v.normalizedLogNorm_pos.le]

theorem period_envelope (v : V) {x y : X} (hx : HeightLE x 0)
    {t : ℝ≥0} (same : v.pairing.SamePairing (t • y) (t • x))
    {k : ℝ} (pos : 0 ≤ k) (price : k ≤ v.normalizedLogNorm * t)
    {Λ : ℝ≥0} (lip : k * dist y x ≤ (Λ:ℝ)) (u : X) :
    k * (⟪u,y⟫ - ⟪u,x⟫) ≤ lipschitzHeight Λ u := by
  refine le_ciInf fun q => ?_
  obtain ⟨⟨z,c⟩,mem⟩ := q
  change _ ≤ c - (0 : X → ℝ) z + Λ * dist z u
  rw [Pi.zero_apply,sub_zero]
  have hz : HeightLE z c := height_iff_closure.mpr (subset_closure mem)
  have localBound : k * (⟪z,y⟫ - ⟪z,x⟫) ≤ c := by
    rcases le_total 0 (⟪z,y⟫ - ⟪z,x⟫) with ge | le
    · exact (mul_le_mul_of_nonneg_right price ge).trans (period_separation v hx same hz)
    exact (mul_nonpos_of_nonneg_of_nonpos pos le).trans (nonneg_of_mem_heightWitnesses mem)
  have control := inner_sub_sub_add_le_dist_mul_dist u z y x
  rw [dist_comm u z] at control
  linarith only [localBound,mul_le_mul_of_nonneg_left control pos,
    mul_le_mul_of_nonneg_right lip (dist_nonneg (x := z) (y := u))]

theorem half_to_sum (x y : X) :
    dist y ((1/2 : ℝ≥0) • (y ∔ x)) = dist y x / 2 := by
  apply (sq_eq_sq₀ dist_nonneg (div_nonneg dist_nonneg (by norm_num))).mp
  rw [dist_sq_eq,div_pow,dist_sq_eq,CatZeroCone.norm_smul,CatZeroCone.inner_smul_right,
    inner_self_coneAdd,mul_pow,norm_coneAdd_sq]
  norm_num
  ring

theorem exact_period_height (v : V) {x y : X} (hx : HeightLE x 0)
    (total : HeightLE (y ∔ x) 0) (norm : ‖y‖ = ‖x‖)
    {t : ℝ≥0} (same : v.pairing.SamePairing (t • y) (t • x))
    {Λ : ℝ≥0} (cap : (Λ:ℝ) ≤ v.normalizedLogNorm * t * dist y x) :
    lipschitzHeight Λ y = (Λ:ℝ) * (dist y x / 2) := by
  have mid : HeightLE ((1/2 : ℝ≥0) • (y ∔ x)) 0 := by simpa using total.smul (1/2)
  have upper := lipschitzHeight_le_add_dist (Λ := Λ) (T := 0) (x := y)
    (y := (1/2 : ℝ≥0) • (y ∔ x))
  rw [at_zero mid,zero_add,half_to_sum] at upper
  refine upper.antisymm ?_
  rcases (dist_nonneg (x := y) (y := x)).eq_or_lt with zero | pos
  · rw [← zero,zero_div,mul_zero]
    exact lipschitzHeight_nonneg
  have eq : ⟪y,y⟫ - ⟪y,x⟫ = dist y x ^ 2 / 2 := by
    rw [CatZeroCone.inner_self,dist_sq_eq,norm]
    ring
  have lower := period_envelope v hx same (div_nonneg Λ.coe_nonneg pos.le)
    ((div_le_iff₀ pos).mpr cap) (Λ := Λ) (div_mul_cancel₀ _ pos.ne').le y
  rw [eq] at lower
  refine le_trans (le_of_eq ?_) lower
  field_simp

end JetGeometry
