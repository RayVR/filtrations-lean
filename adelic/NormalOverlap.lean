import LineIntegrals
import ShearUnique

/-!
# An overlap from one normal random variable

Take the smaller of two exponentials. Only the first
exponent varies with the normal random variable. The
second gives a constant upper bound for the integrand.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped NNReal ENNReal

namespace HeightGeometry.Lines

variable {F G : ℝ → ℝ → ℝ} {C D a b t : ℝ}

variable (q : ℝ≥0) (A B : ℝ)
local notation "γ" => (gaussianReal 0 q)


theorem exp_eval (c d : ℝ) : (∫ z, exp (c+d*z) ∂γ) = exp (c+q*d^2/2) := by
  have mg : (∫ z, exp (d*z) ∂γ) = exp (q*d^2/2) := by
    simpa only [mgf,zero_mul,zero_add] using
      congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := q)) d
  simp_rw [exp_add,integral_const_mul,mg]

theorem normal_exp_int (c d : ℝ) : Integrable (fun z => exp (c+d*z)) γ := by
  simp_rw [exp_add]
  exact (integrable_exp_mul_gaussianReal d).const_mul _

/-- The lesser of a log-normal variable and a constant, in expectation. -/
def common (u v : ℝ) : ℝ :=
  ∫ z, min (exp (u+A+z)) (exp (v+B)) ∂γ

theorem common_int (u v : ℝ) :
    Integrable (fun z => min (exp (u+A+z)) (exp (v+B))) γ := by
  refine (integrable_const (exp (v+B))).mono' (by fun_prop) (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (le_min (exp_pos _).le (exp_pos _).le)]
  exact min_le_right _ _

theorem common_bounded : BoundedByEntries (common q A B) (A+q/2) B := by
  constructor
  · rw [continuous_iff_continuousAt]
    intro p
    let f (x : ℝ × ℝ) (z : ℝ) := min (exp (x.1+A+z)) (exp (x.2+B))
    refine continuousAt_of_dominated (F := f) (.of_forall fun _ => by unfold f; fun_prop)
      ?_ (integrable_const (exp (p.2+1+B))) (.of_forall fun _ => by unfold f; fun_prop)
    filter_upwards [(continuous_snd.tendsto p).eventually_lt_const
      (lt_add_one p.2)] with x hx
    refine .of_forall fun z => ?_
    unfold f
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (exp_pos _).le (exp_pos _).le)]
    exact (min_le_right _ _).trans (exp_le_exp.mpr (add_le_add_left hx.le B))
  intro u v
  refine ⟨integral_nonneg fun _ => le_min (exp_pos _).le (exp_pos _).le,le_min ?_ ?_⟩
  · have h := integral_mono_of_nonneg (μ := γ)
      (f := fun z => min (exp (u+A+z)) (exp (v+B)))
      (.of_forall fun _ => le_min (exp_pos _).le (exp_pos _).le)
      (normal_exp_int q (u+A) 1) (.of_forall fun z => by simp)
    rw [exp_eval] at h
    simpa only [common,one_pow,mul_one,add_assoc] using h
  simpa only [common,integral_const,probReal_univ,one_smul] using
    integral_mono (common_int q A B u v) (integrable_const (exp (v+B)))
      (fun _ => min_le_right _ _)

end HeightGeometry.Lines
