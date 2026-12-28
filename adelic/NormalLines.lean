import NormalOverlap

/-!
# The line integrals of a log-normal overlap

The integral in the difference variable is explicit.
The integral in the normal variable then uses its
Laplace transform at a single real parameter.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped NNReal ENNReal

namespace HeightGeometry.Lines

variable {F G : ℝ → ℝ → ℝ} {C D a b t : ℝ}

variable (q : ℝ≥0) (A B : ℝ)
local notation "γ" => (gaussianReal 0 q)


theorem common_lines (ha : 0 < a) (hb : 0 < b) (sum : a+b=1) (s : ℝ) :
    (∫ r, common q A B (s-b*r) (s+a*r)) =
      exp (s+a*A+b*B+q*a^2/2)/(a*b) := by
  let f (z r : ℝ) := peak a b (s+A+z) (s+B) r
  have val (z : ℝ) : (∫ r, f z r) = exp (s+a*A+b*B+a*z)/(a*b) := by
    rw [show f z = peak a b (s+A+z) (s+B) from rfl,peak_value ha hb sum]
    congr 2
    linarith only [congrArg (· * s) sum]
  have cont : Continuous (Function.uncurry f) := by
    unfold f peak Function.uncurry
    fun_prop
  have hi : Integrable (Function.uncurry f) ((γ).prod volume) := by
    rw [integrable_prod_iff cont.aestronglyMeasurable]
    refine ⟨.of_forall (fun _ => peak_int ha hb _ _),?_⟩
    have nn (z r : ℝ) : 0 ≤ f z r := le_min (exp_pos _).le (exp_pos _).le
    simp only [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_of_nonneg (nn _ _),val]
    exact (normal_exp_int q _ _).div_const _
  have eq (r : ℝ) : common q A B (s-b*r) (s+a*r) = ∫ z, f z r ∂γ := by
    unfold common f peak
    apply integral_congr_ae
    refine .of_forall fun z => ?_
    dsimp only
    rw [show s-b*r+A+z = s+A+z-b*r by ring,show s+a*r+B = s+B+a*r by ring]
  simp_rw [eq]
  rw [← integral_integral_swap (f := f) hi]
  simp_rw [val,integral_div,exp_eval]

end HeightGeometry.Lines
