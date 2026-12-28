import EntropyDegrees
import RankGenerated
import New.Lift.Pencil.CheapestLifts

/-!
# The cheapest lift from tests on generated points

The residue target can be arbitrary. A test uses one finite
construction from partition profiles and one positive parameter.
The maximum need not be attained by a finite construction.
Its least upper bound is the squared norm of the cheapest lift.
The deficit controls squared distance to that lift.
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


/-- The scalar score uses the reduction, the metric and rank values. -/
def liftScore (x : X) (t : ℝ) : ℝ :=
  2*(⟪τ,X.reduce x⟫ - χ*rankPrice Λ x t) - ‖x‖^2

theorem lift_gap {x : X} (hx : IsCentered x) {t : ℝ} (ht : 0 < t) :
    liftScore Λ χ τ x t + dist lifted x^2 ≤ ‖lifted‖^2 := by
  have low := (height_by_price Λ x _).mp le_rfl t ht
  have le : reward(x) ≤ ⟪lifted,x⟫ := isGradientOn_cheapestLift.le_inner _ hx.mem
  unfold liftScore
  rw [dist_sq_eq]
  linarith only [le,mul_le_mul_of_nonneg_left low χ.coe_nonneg]

theorem lift_tests {f : X → ℝ} (ct : Continuous f)
    (test : ∀ x : X, RankGenerated X x → ∀ t : ℝ, 0 < t → liftScore Λ χ τ x t ≤ f x) :
    ∀ x : X, IsCentered x → 2*reward(x) - ‖x‖^2 ≤ f x := by
  have red := X.isConeEmbedding_reduce.isometry.continuous
  have cl : IsClosed {x : X | 2*reward(x) - ‖x‖^2 ≤ f x} :=
    isClosed_le (by fun_prop) ct
  have keep (x : X) (mem : RankGenerated X x) : 2*reward(x) - ‖x‖^2 ≤ f x := by
    by_cases hχ : (χ:ℝ) = 0
    · simpa only [liftScore,hχ,zero_mul] using test x mem 1 one_pos
    have pos : 0 < 2*(χ:ℝ) := mul_pos two_pos (lt_of_le_of_ne χ.coe_nonneg (Ne.symm hχ))
    have le : (2*⟪τ,X.reduce x⟫-‖x‖^2-f x)/(2*χ) ≤ lipschitzHeight Λ x := by
      apply (height_by_price Λ x _).mpr
      intro t ht
      rw [div_le_iff₀ pos]
      have h := test x mem t ht
      unfold liftScore at h
      linarith only [h]
    rw [div_le_iff₀ pos] at le
    linarith only [le]
  intro x hx
  have mem : x ∈ closure {w : X | RankGenerated X w} := (centered_from_ranks X).symm ▸ hx.mem
  exact closure_minimal (s := {w : X | RankGenerated X w}) (fun _ h => keep _ h) cl mem

theorem norm_lift_iff (b : ℝ) :
    ‖lifted‖^2 ≤ b ↔
      ∀ x : X, RankGenerated X x → ∀ t : ℝ, 0 < t → liftScore Λ χ τ x t ≤ b := by
  refine ⟨fun h x hx t ht => ?_,fun cap => ?_⟩
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans ((lift_gap Λ χ τ hx.centered ht).trans h)
  have high := lift_tests Λ χ τ continuous_const cap lifted inferInstance
  have low : ‖lifted‖^2 ≤ reward(lifted) := isGradientOn_cheapestLift.norm_sq_le
  linarith only [high,low]

theorem lift_from_ranks (y : X) :
    y = lifted ↔
      (∀ x : X, RankGenerated X x → ∀ t : ℝ, 0 < t →
        liftScore Λ χ τ x t + dist y x^2 ≤ ‖y‖^2) ∧
      (∀ b : ℝ, (∀ x : X, RankGenerated X x → ∀ t : ℝ, 0 < t → liftScore Λ χ τ x t ≤ b) →
        ‖y‖^2 ≤ b) := by
  constructor
  · rintro rfl
    exact ⟨fun _ hx _ ht => lift_gap Λ χ τ hx.centered ht,fun b => (norm_lift_iff Λ χ τ b).mpr⟩
  rintro ⟨gap,least⟩
  have high := lift_tests Λ χ τ (f := fun x => ‖y‖^2 - dist y x^2) (by fun_prop)
    (fun x hx t ht => le_sub_iff_add_le.mpr (gap x hx t ht)) lifted inferInstance
  have small := least _ ((norm_lift_iff Λ χ τ _).mp le_rfl)
  have low : ‖lifted‖^2 ≤ reward(lifted) := isGradientOn_cheapestLift.norm_sq_le
  exact dist_le_zero.mp (by nlinarith only [small,high,low])

end HeightGeometry
