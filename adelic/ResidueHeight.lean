import LiftImage

/-!
# Recognition of the centered image with its extended height

Use one test at each positive integer n. The Lipschitz constant
is n and the penalty is 1/n. The tests at all sufficiently large
integers characterize the complete epigraph in residue space.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit FiltrationCone Filter Topology
  Finset ParabolicBundle ModP Discrete EntropyCone DigitProfile RealFiltration
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}


variable (τ : X.LimitFiltrationModP)

/-- One real number per positive integer and residue target. -/
def residueValue (n : ℕ) : ℝ := liftValue n (n:ℝ≥0)⁻¹ τ

private theorem reciprocal :
    Tendsto (fun n : ℕ => (n:ℝ≥0)⁻¹) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  change 0 < (n:ℝ≥0)⁻¹
  positivity

theorem lift_bound (n : ℕ) : residueValue τ n ≤ liftValue 0 0 τ := by
  unfold residueValue
  rw [lift_unpriced 0 τ n]
  have le := lift_secant n 0 τ (n:ℝ≥0)⁻¹
  rw [NNReal.coe_zero,sub_zero] at le
  apply sub_nonneg.mp
  apply le_trans _ le
  exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) lipschitzHeight_nonneg)

theorem residue_limit {a b : ℝ} (above : liftValue 0 0 τ ≤ a)
    (cap : ∀ᶠ n : ℕ in atTop, a - residueValue τ n ≤ 2*(n:ℝ)⁻¹*b) :
    a = liftValue 0 0 τ ∧ HeightLE (cheapestLift 0 0 τ) b := by
  have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have small : Tendsto (fun n : ℕ => 2*(n:ℝ)⁻¹*b) atTop (𝓝 0) := by
    simpa using (inv.const_mul 2).mul_const b
  have le : a - liftValue 0 0 τ ≤ 0 := by
    apply ge_of_tendsto small
    filter_upwards [cap] with n hn
    exact (sub_le_sub_left (lift_bound τ n) a).trans hn
  refine ⟨le_antisymm (sub_nonpos.mp le) above,fun Λ => ?_⟩
  rw [mul_zero,add_zero,lift_zero 0 τ Λ]
  apply le_of_tendsto ((lift_derivative Λ 0 τ).comp reciprocal)
  filter_upwards [cap,eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually_ge_atTop Λ] with n hn pos long
  simp only [Function.comp_apply,zero_add,NNReal.coe_inv,NNReal.coe_natCast]
  rw [div_le_iff₀ (by positivity),lift_unpriced Λ τ 0]
  have less : residueValue τ n ≤ liftValue Λ (n:ℝ≥0)⁻¹ τ := lift_antitone Λ _ τ long
  linarith only [hn,less,above]

theorem residue_height (b : ℝ) :
    (∃ x : X, IsCentered x ∧ X.reduce x = τ ∧ HeightLE x b) ↔
      ∀ᶠ n : ℕ in atTop, ‖τ‖^2 - residueValue τ n ≤ 2*(n:ℝ)⁻¹*b := by
  constructor
  · rintro ⟨x,hx,rfl,h⟩
    filter_upwards with n
    have le := lift_minimum n (n:ℝ≥0)⁻¹ (X.reduce x) hx
    rw [dist_self,NNReal.coe_inv,NNReal.coe_natCast] at le
    have hi := h n
    rw [mul_zero,add_zero] at hi
    unfold residueValue
    linarith only [(le_add_of_nonneg_right (sq_nonneg _)).trans le,
      mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (n:ℝ)⁻¹)]
  intro h
  have bound : liftValue 0 0 τ ≤ ‖τ‖^2 := by
    rw [lift_value_eq]
    exact pow_le_pow_left₀ (CatZeroCone.norm_nonneg _) norm_cheapestLift_le _
  obtain ⟨eq,price⟩ := residue_limit τ bound h
  obtain ⟨x,hx,red⟩ := (residue_image 0 τ).mp eq.symm
  exact ⟨_,inferInstance,by rw [← red,lift_exact 0 hx],price⟩

end HeightGeometry
