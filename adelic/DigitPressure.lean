import ResidueHeight
import New.Lift.FullNorm.Rules

/-!
# One scalar test for full norm and height

The profile supplies a candidate squared norm. Comparison with
the residue values tests full norm and the height bound together.
The slope at price zero gives the height of a digit point even
when the full norm condition fails.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit FiltrationCone Filter Topology
  Finset ParabolicBundle ModP Discrete EntropyCone DigitProfile RealFiltration
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}

variable {κ : Type} [Fintype κ] {a : κ → DigitProfile} {W : SampleSpace → κ → 𝓞 F}
local notation "z" => X.digitPoint a W
local notation "τ" => X.limitDigitFiltration a W

theorem digit_value (Λ : ℝ≥0) : liftValue Λ 0 τ = ‖z‖^2 := by
  rw [lift_value_eq,cheapestLift_zero]

theorem full_norm_iff (Λ : ℝ≥0) (compact : IsCompactlySupported a)
    (fin : DependsOnFinite W) :
    X.HasFullNorm a W ↔ liftValue Λ 0 τ = profileInner a a := by
  rw [digit_value]
  exact ⟨fun h => h.norm_sq_eq, fun h => (hasFullNorm_and_reduce_eq compact fin h.ge).1⟩

theorem digit_height (b : ℝ) :
    HeightLE z b ↔
      ∀ᶠ n : ℕ in atTop, liftValue 0 0 τ - residueValue τ n ≤ 2*(n:ℝ)⁻¹*b := by
  constructor
  · intro h
    filter_upwards [eventually_gt_atTop 0] with n hn
    have le := h n
    rw [mul_zero,add_zero,← cheapestLift_zero (Λ := n)] at le
    have cap := (lift_height n 0 τ b).mp le (n:ℝ≥0)⁻¹ (by positivity)
    rw [zero_add,NNReal.coe_inv,NNReal.coe_natCast,lift_unpriced n τ 0] at cap
    exact cap
  intro cap
  simpa only [cheapestLift_zero] using (residue_limit τ le_rfl cap).2

theorem digit_price (Λ χ : ℝ≥0) :
    2*χ*lipschitzHeight Λ z ≤ ‖z‖^2 - liftValue Λ χ τ + ((χ:ℝ)*Λ)^2 -
      (dist z (cheapestLift Λ χ τ) - χ*Λ)^2 := by
  have le := (lift_variation Λ 0 τ χ).2
  rw [zero_add,digit_value,cheapestLift_zero] at le
  linarith only [le]

theorem full_norm_height (compact : IsCompactlySupported a) (fin : DependsOnFinite W)
    (b : ℝ) :
    X.HasFullNorm a W ∧ HeightLE z b ↔
      ∀ᶠ n : ℕ in atTop, profileInner a a - residueValue τ n ≤ 2*(n:ℝ)⁻¹*b := by
  rw [full_norm_iff 0 compact fin,digit_height]
  constructor
  · rintro ⟨eq,h⟩
    exact eq ▸ h
  intro h
  have bound : liftValue 0 0 τ ≤ profileInner a a := by
    rw [lift_value_eq,← profileNorm_sq]
    exact pow_le_pow_left₀ (CatZeroCone.norm_nonneg _)
      (norm_cheapestLift_le.trans (X.norm_limitDigitFiltration_le compact)) _
  have eq := (residue_limit τ bound h).1
  exact ⟨eq.symm,eq ▸ h⟩

end HeightGeometry
