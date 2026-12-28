import LiftVariation

/-!
# The residue image and its distance

At zero price the difference of two squared norms gives the
squared distance to the image of the centered cone.
At positive price the same formula adds the height penalty.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit FiltrationCone Filter Topology
  Finset ParabolicBundle ModP Discrete EntropyCone DigitProfile RealFiltration
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}

variable (Λ χ : ℝ≥0) (τ : X.LimitFiltrationModP)
local notation "lifted" => (cheapestLift Λ χ τ)
local notation "reward(" x ")" =>
  (⟪τ,FiltrationCone.reduce X x⟫ - χ*lipschitzHeight Λ x)


theorem lift_cost :
    ‖τ‖^2 - liftValue Λ χ τ =
      dist τ (X.reduce lifted)^2 + 2*χ*lipschitzHeight Λ lifted := by
  have le : reward(lifted) ≤ ⟪lifted,lifted⟫ :=
    isGradientOn_cheapestLift.le_inner _ IsCentered.mem
  have ge : ‖lifted‖^2 ≤ reward(lifted) := isGradientOn_cheapestLift.norm_sq_le
  have same := X.isConeEmbedding_reduce.map_inner lifted lifted
  rw [CatZeroCone.inner_self,CatZeroCone.inner_self] at same
  rw [CatZeroCone.inner_self] at le
  rw [lift_value_eq,dist_sq_eq,same]
  linarith only [le,ge]

theorem lift_minimum {x : X} (hx : IsCentered x) :
    ‖τ‖^2 - liftValue Λ χ τ + dist lifted x^2 ≤
      dist τ (X.reduce x)^2 + 2*χ*lipschitzHeight Λ x := by
  have le : reward(x) ≤ ⟪lifted,x⟫ := isGradientOn_cheapestLift.le_inner _ hx.mem
  have same := X.isConeEmbedding_reduce.map_inner x x
  rw [CatZeroCone.inner_self,CatZeroCone.inner_self] at same
  rw [lift_value_eq,dist_sq_eq,dist_sq_eq,same]
  linarith only [le]

theorem lift_antitone {Λ' : ℝ≥0} (le : Λ ≤ Λ') :
    liftValue Λ' χ τ ≤ liftValue Λ χ τ := by
  have best := lift_minimum Λ χ τ (x := cheapestLift Λ' χ τ) inferInstance
  have cost := lift_cost Λ' χ τ
  have hi := lipschitzHeight_mono (x := cheapestLift Λ' χ τ) le
  linarith only [cost,(le_add_of_nonneg_right (sq_nonneg _)).trans best,
    mul_le_mul_of_nonneg_left hi χ.coe_nonneg]

theorem lift_zero (Λ' : ℝ≥0) : cheapestLift Λ 0 τ = cheapestLift Λ' 0 τ := by
  simp [cheapestLift]

theorem lift_unpriced (Λ' : ℝ≥0) : liftValue Λ 0 τ = liftValue Λ' 0 τ := by
  rw [lift_value_eq,lift_value_eq,lift_zero Λ τ Λ']

theorem lift_exact {x : X} (hx : IsCentered x) :
    cheapestLift Λ 0 (X.reduce x) = x := by
  have close := lift_minimum Λ 0 (X.reduce x) hx
  rw [lift_cost] at close
  simp only [NNReal.coe_zero,mul_zero,zero_mul,add_zero,dist_self,zero_pow,
    OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true] at close
  exact dist_le_zero.mp (by nlinarith only [(le_add_of_nonneg_left (sq_nonneg _)).trans close])

theorem residue_image :
    liftValue Λ 0 τ = ‖τ‖^2 ↔ ∃ x : X, IsCentered x ∧ X.reduce x = τ := by
  constructor
  · intro eq
    have h := lift_cost Λ 0 τ
    rw [eq,sub_self,NNReal.coe_zero,mul_zero,zero_mul,add_zero] at h
    exact ⟨_,inferInstance,(dist_eq_zero.mp (sq_eq_zero_iff.mp h.symm)).symm⟩
  rintro ⟨x,hx,rfl⟩
  have h := lift_cost Λ 0 (X.reduce x)
  rw [lift_exact Λ hx,dist_self,NNReal.coe_zero,mul_zero,zero_mul,add_zero] at h
  linarith only [h]

end HeightGeometry
