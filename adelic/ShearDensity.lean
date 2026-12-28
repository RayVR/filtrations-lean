import ShearMoments

/-!
# Finite measures from horizontal sections

Each horizontal section is a density of finite mass.
Its exponential moments exist near zero.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped NNReal ENNReal

namespace HeightGeometry.Lines

variable {F G : ℝ → ℝ → ℝ} {C D a b t : ℝ}


def density (F : ℝ → ℝ → ℝ) (s r : ℝ) : ℝ≥0 := (F s r).toNNReal

def horizontal (F : ℝ → ℝ → ℝ) (s : ℝ) : Measure ℝ :=
  volume.withDensity (fun r => (density F s r : ℝ≥0∞))

namespace Decays

variable (h : Decays F C)
include h

theorem density_val (s r : ℝ) : (density F s r : ℝ) = F s r := Real.coe_toNNReal _ (h.2 _ _).1

theorem density_meas (s : ℝ) : Measurable (density F s) :=
  (h.continuous (u := fun _ => s) continuous_const continuous_id').measurable.real_toNNReal

theorem exp_moment (s : ℝ) (v : ℝ) (hv : |v| < 1/2) :
    Integrable (fun r => exp (v*r)) (horizontal F s) := by
  rw [horizontal,integrable_withDensity_iff_integrable_smul₀ (h.density_meas s).aemeasurable]
  simp only [NNReal.smul_def,h.density_val,smul_eq_mul]
  have hm : Continuous (fun r => F s r * exp (v*r)) :=
    (h.continuous continuous_const continuous_id').mul (by fun_prop)
  refine ((decay_int (sub_pos.mpr hv) 0).const_mul (exp (s+C))).mono'
    hm.aestronglyMeasurable (.of_forall fun r => ?_)
  rw [pow_zero,one_mul,← exp_add,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (h.2 _ _).1 (exp_pos _).le)]
  refine (mul_le_mul_of_nonneg_right (h.2 s r).2 (exp_pos (v*r)).le).trans ?_
  rw [← exp_add]
  apply exp_le_exp.mpr
  linarith only [le_abs_self (v*r),abs_mul v r]

theorem finite (s : ℝ) : IsFiniteMeasure (horizontal F s) := by
  have hi : Integrable (fun _ => (1:ℝ)) (horizontal F s) := by
    simpa using h.exp_moment s 0 (by norm_num)
  exact (integrable_const_iff.mp hi).resolve_left one_ne_zero

theorem moment_eq (s : ℝ) (n : ℕ) :
    (∫ r, r^n ∂horizontal F s) = lineMoment F n 0 s := by
  rw [horizontal,integral_withDensity_eq_integral_smul₀ (h.density_meas s).aemeasurable]
  simp only [lineMoment,NNReal.smul_def,h.density_val,smul_eq_mul,zero_mul,add_zero,
    mul_comm (F s _)]

end Decays
end HeightGeometry.Lines
