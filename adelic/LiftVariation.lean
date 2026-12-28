import LiftScores

/-!
# Variation in the price of a lift

The target can lie outside the image of reduction. The value at
zero already discounts its distance to the centered cone.
Differences of values recover the height of the nearest point.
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


/-- The supremum of the scores of the generated points. -/
def liftValue : ℝ :=
  sSup {b : ℝ | ∃ x : X, RankGenerated X x ∧
    ∃ t : ℝ, 0 < t ∧ liftScore Λ χ τ x t = b}

theorem lift_value_eq : liftValue Λ χ τ = ‖lifted‖^2 := by
  unfold liftValue
  apply IsLUB.csSup_eq
  · rw [isLUB_iff_le_iff]
    intro b
    rw [norm_lift_iff]
    constructor
    · rintro h _ ⟨x,hx,t,ht,rfl⟩
      exact h x hx t ht
    exact fun h x hx t ht => h ⟨x,hx,t,ht,rfl⟩
  exact ⟨_,_,.seed (.block 1 ∅),1,one_pos,rfl⟩

theorem lift_secant (ψ : ℝ≥0) :
    dist lifted (cheapestLift Λ ψ τ)^2 +
      2*((ψ:ℝ)-χ)*lipschitzHeight Λ (cheapestLift Λ ψ τ) ≤
      liftValue Λ χ τ - liftValue Λ ψ τ := by
  let q := cheapestLift Λ ψ τ
  have high : reward(q) ≤ ⟪lifted,q⟫ :=
    isGradientOn_cheapestLift.le_inner _ IsCentered.mem
  have low : ‖q‖^2 ≤ ⟪τ,X.reduce q⟫ - ψ*lipschitzHeight Λ q :=
    isGradientOn_cheapestLift.norm_sq_le
  rw [lift_value_eq,lift_value_eq,dist_sq_eq]
  change ‖lifted‖^2 + ‖q‖^2 - 2*⟪lifted,q⟫ +
    2*((ψ:ℝ)-χ)*lipschitzHeight Λ q ≤ ‖lifted‖^2 - ‖q‖^2
  linarith only [high,low]

theorem lift_variation (s : ℝ≥0) :
    let d := dist lifted (cheapestLift Λ (χ+s) τ)
    let err := liftValue Λ (χ+s) τ - liftValue Λ χ τ + 2*s*lipschitzHeight Λ lifted
    d^2 ≤ err ∧ err + (d-s*Λ)^2 ≤ ((s:ℝ)*Λ)^2 := by
  dsimp only
  have l := lift_secant Λ (χ+s) τ χ
  rw [dist_comm,NNReal.coe_add] at l
  have u := lift_secant Λ χ τ (χ+s)
  rw [NNReal.coe_add] at u
  have le := lipschitzHeight_le_add_dist (Λ := Λ) (T := (0 : X → ℝ))
    (x := lifted) (y := cheapestLift Λ (χ+s) τ)
  exact ⟨by linarith only [l], by linarith only [u,mul_le_mul_of_nonneg_left le s.coe_nonneg]⟩

theorem lift_price_dist (s : ℝ≥0) :
    dist lifted (cheapestLift Λ (χ+s) τ) ≤ s*Λ := by
  obtain ⟨low,high⟩ := lift_variation Λ χ τ s
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    (low.trans ((le_add_of_nonneg_right (sq_nonneg _)).trans high))

theorem lift_derivative :
    Tendsto (fun s : ℝ≥0 => (liftValue Λ χ τ - liftValue Λ (χ+s) τ)/(2*s))
      (𝓝[>] 0) (𝓝 (lipschitzHeight Λ lifted)) := by
  have t : Tendsto (fun s : ℝ≥0 => lipschitzHeight Λ lifted - (s:ℝ)*Λ^2/2)
      (𝓝[>] 0) (𝓝 (lipschitzHeight Λ lifted)) := by
    have cont : Continuous (fun s : ℝ≥0 => lipschitzHeight Λ lifted - (s:ℝ)*Λ^2/2) :=
      by fun_prop
    simpa using cont.continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with s hs
    have pos : 0 < (s:ℝ) := NNReal.coe_pos.mpr hs
    rw [le_div_iff₀ (by positivity)]
    have h := (lift_variation Λ χ τ s).2
    linarith only [(le_add_of_nonneg_right (sq_nonneg _)).trans h]
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  have pos : 0 < (s:ℝ) := NNReal.coe_pos.mpr hs
  rw [div_le_iff₀ (by positivity)]
  linarith only [(sq_nonneg _).trans (lift_variation Λ χ τ s).1]

theorem lift_height (c : ℝ) :
    lipschitzHeight Λ lifted ≤ c ↔ ∀ s : ℝ≥0, 0 < s →
      liftValue Λ χ τ - liftValue Λ (χ+s) τ ≤ 2*s*c := by
  constructor
  · intro h s _
    linarith only [(sq_nonneg _).trans (lift_variation Λ χ τ s).1,
      mul_le_mul_of_nonneg_left h s.coe_nonneg]
  intro cap
  apply le_of_tendsto (lift_derivative Λ χ τ)
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  have pos : 0 < (s:ℝ) := NNReal.coe_pos.mpr hs
  rw [div_le_iff₀ (by positivity)]
  linarith only [cap s hs]

end HeightGeometry
