import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.CentralLimitTheorem

/-!
# Error for one argument of a characteristic function

Compare a point on the unit circle and a Gaussian factor
with their quadratic expansions. The total remainder is
at most cubic near zero and at most quadratic everywhere.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real Finset
open scoped ENNReal NNReal

namespace HeightGeometry.Mixture

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
  {u v : ℝ}


/-- The characteristic function of a point mass at u, at frequency one. -/
def phase (u : ℝ) : ℂ := Complex.exp (u * Complex.I)

/-- The error after the quadratic term in the characteristic function. -/
def defect (u : ℝ) : ℂ := phase u - (1 + u * Complex.I - (u:ℂ)^2/2)

/-- The sum of the errors for a point mass and a centered Gaussian. -/
def error (u : ℝ) : ℝ := ‖defect u‖ + (exp (-(u^2/2)) - 1 + u^2/2)

theorem phase_norm (u : ℝ) : ‖phase u‖ = 1 := Complex.norm_exp_ofReal_mul_I u

theorem error_nonneg (u : ℝ) : 0 ≤ error u :=
  add_nonneg (norm_nonneg _) (by linarith only [Real.add_one_le_exp (-(u^2/2))])

theorem defect_small (hu : |u| ≤ 1) : ‖defect u‖ ≤ |u|^3 := by
  have le : ‖(u:ℂ) * Complex.I‖ ≤ 1 := by simpa [norm_mul] using hu
  have r := Complex.exp_bound le (by decide : 0 < 3)
  have s : (∑ j ∈ range 3, ((u:ℂ) * Complex.I)^j / ↑j.factorial) =
      1 + (u:ℂ)*Complex.I - (u:ℂ)^2/2 := by
    norm_num [sum_range_succ,Nat.factorial,mul_pow,Complex.I_sq]
    ring
  rw [s] at r
  apply r.trans
  norm_num [norm_mul,Nat.factorial]
  linarith [show 0 ≤ |u|^3 by positivity]

theorem error_small (hu : |u| ≤ 1) : error u ≤ 2*|u|^3 := by
  have h2 : u^2 ≤ 1 := by nlinarith [sq_abs u,abs_nonneg u]
  have h4 : |u|^3 * |u| ≤ |u|^3 := mul_le_of_le_one_right (by positivity) hu
  have le := abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (x := -(u^2/2)) (by rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ u^2/2)]; linarith))
  unfold error
  rw [← sq_abs u] at le ⊢
  nlinarith only [defect_small hu,le.2,h4,show 0 ≤ |u|^3 by positivity]

theorem defect_bound (u : ℝ) :
    ‖defect u‖ ≤ 2 + |u| + u^2/2 := by
  apply (norm_sub_le ..).trans
  refine (add_le_add le_rfl (norm_sub_le ..)).trans ?_
  refine (add_le_add le_rfl (add_le_add (norm_add_le ..) le_rfl)).trans ?_
  simp [phase_norm,norm_pow]
  linarith

theorem error_bound (u : ℝ) : error u ≤ 4*u^2 := by
  rcases le_total |u| 1 with small|large
  · refine (error_small small).trans ?_
    rw [pow_succ,sq_abs]
    nlinarith only [mul_le_of_le_one_right (sq_nonneg u) small,sq_nonneg u]
  have le : exp (-(u^2/2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg u])
  unfold error
  nlinarith only [defect_bound u,le,large,sq_abs u]

theorem error_continuous : Continuous error := by
  unfold error defect phase
  fun_prop

end HeightGeometry.Mixture
