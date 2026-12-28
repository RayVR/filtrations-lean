import NormalScaling

/-!
# A deterministic estimate for a finite average

For real arguments in a block, replace the average of the
phases by a positive exponential. The price is bounded by
the absolute mean of the arguments plus the mean error.
This estimate needs no bound on the largest argument.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real Finset
open scoped ENNReal NNReal

namespace HeightGeometry.Mixture

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
  {u v : ℝ}

variable {I J : Type} [Fintype I] [Fintype J]
local notation "N" => (Fintype.card J)
local notation "m" => (Fintype.card I)


def avgPhase (f : J → ℝ) : ℂ := (∑ j, phase (f j)) / N

def amount (f : J → ℝ) : ℝ := (∑ j, (f j)^2/2) / N

theorem avg_norm (f : J → ℝ) : ‖avgPhase f‖ ≤ 1 := by
  unfold avgPhase
  rw [norm_div,Complex.norm_natCast]
  have h := norm_sum_le univ (fun j => phase (f j))
  simp only [phase_norm,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  exact (div_le_div_of_nonneg_right h (by positivity)).trans (div_self_le_one _)

theorem amount_nonneg (f : J → ℝ) : 0 ≤ amount f := by unfold amount; positivity

theorem avg_deviation [Nonempty J] (f : J → ℝ) :
    ‖avgPhase f - (1 - (amount f:ℂ))‖ ≤
      |∑ j, f j| / N + (∑ j, ‖defect (f j)‖) / N := by
  have eq : avgPhase f - (1 - (amount f:ℂ)) =
      ((∑ j, f j : ℝ):ℂ) * Complex.I / N + (∑ j, defect (f j)) / N := by
    unfold avgPhase amount defect
    rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    push_cast
    rw [← sum_mul]
    have ne : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
    ring
  rw [eq]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_div,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs,
      Complex.norm_natCast]
  rw [norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le ..) (by positivity)

theorem avg_exp [Nonempty J] (f : J → ℝ) :
    exp (-amount f) ≤ (∑ j, exp (-(f j^2/2))) / N := by
  have ne : (N:ℝ) ≠ 0 := by positivity
  have w : (∑ _ : J, (N:ℝ)⁻¹) = 1 := by simp [ne]
  have b := convexOn_exp.map_sum_le (p := fun j => -(f j^2/2))
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg N)) w (fun _ _ => trivial)
  simpa only [smul_eq_mul,← mul_sum,sum_neg_distrib,mul_neg,amount,div_eq_inv_mul] using b

theorem avg_bound [Nonempty J] (f : J → ℝ) :
    ‖avgPhase f - (exp (-amount f) : ℂ)‖ ≤
      |∑ j, f j| / N + (∑ j, error (f j)) / N := by
  have eq : ‖1 - (amount f:ℂ) - (exp (-amount f) : ℂ)‖ =
      exp (-amount f) - (1 - amount f) := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos,neg_sub]
    linarith only [Real.add_one_le_exp (-amount f)]
  have ne : (N:ℝ) ≠ 0 := by positivity
  apply (norm_sub_le_norm_sub_add_norm_sub _ (1 - (amount f:ℂ)) _).trans
  rw [eq]
  refine (add_le_add (avg_deviation f) (sub_le_sub (avg_exp f) le_rfl)).trans ?_
  simp only [error,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
    add_div,sub_div,div_self ne,amount]
  linarith

end HeightGeometry.Mixture
