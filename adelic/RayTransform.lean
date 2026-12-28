import LocalMoments

/-!
# A one-sided Laplace transform

A bounded nonnegative function on the positive half-line gives
a finite measure after multiplication by exp(-x). Laplace data
give its moment generating function near zero.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped NNReal ENNReal
namespace HeightGeometry.Quadrant

variable {f g : ℝ → ℝ} {a b : ℝ}
local notation "E(" a "," x ")" => (Real.exp (-(a*x)))
local notation "half" => (volume.restrict (Ioi (0:ℝ)))

local notation "W(" a ")" => (Set.indicator (Ioi (0:ℝ)) (fun x => E(a,x)))

def HalfLine (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, x ≤ 0 → f x = 0) ∧ ∃ C, ∀ x, f x ≤ C

def laplace (f : ℝ → ℝ) (a : ℝ) : ℝ := ∫ x, E(a,x) * f x

theorem weight_int (ha : 0 < a) : Integrable W(a) := by
  rw [integrable_indicator_iff measurableSet_Ioi]
  simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0

theorem weight_nonneg (a x : ℝ) : 0 ≤ W(a) x :=
  Set.indicator_nonneg (s := Ioi 0) (fun y _ => (exp_pos (-(a*y))).le) x

namespace HalfLine
variable (h : HalfLine f)
include h

theorem major {C : ℝ} (k : ∀ x, f x ≤ C) (a x : ℝ) :
    ‖E(a,x) * f x‖ ≤ C * W(a) x := by
  by_cases u : 0 < x
  · rw [indicator_of_mem (show x ∈ Ioi 0 from u),Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (exp_pos _).le (h.2.1 x)),mul_comm C]
    exact mul_le_mul_of_nonneg_left (k _) (exp_pos _).le
  rw [h.2.2.1 x (not_lt.mp u),indicator_of_notMem (show x ∉ Ioi 0 from u)]
  simp

theorem integrable (ha : 0 < a) : Integrable (fun x => E(a,x) * f x) := by
  obtain ⟨C,c⟩ := h.2.2.2
  exact ((weight_int ha).const_mul C).mono'
    ((by fun_prop : Measurable fun x => E(a,x)).mul h.1).aestronglyMeasurable
    (Eventually.of_forall fun x => h.major c a x)

def density (f : ℝ → ℝ) (x : ℝ) : ℝ≥0 := (exp (-x)*f x).toNNReal

def weighted (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x => (density f x : ℝ≥0∞))

theorem density_eq (x : ℝ) : (density f x : ℝ) = exp (-x)*f x :=
  Real.coe_toNNReal _ (mul_nonneg (exp_pos _).le (h.2.1 _))

theorem density_meas : Measurable (density f) :=
  ((by fun_prop : Measurable fun x : ℝ => exp (-x)).mul h.1).real_toNNReal

theorem identity (t x : ℝ) :
    density f x • exp (t*x) = E((1-t),x)*f x := by
  rw [NNReal.smul_def,h.density_eq,smul_eq_mul,mul_right_comm,← exp_add]
  ring_nf

theorem exponential (t : ℝ) (ht : |t| < 1/2) :
    Integrable (fun x => exp (t*x)) (weighted f) := by
  rw [weighted,integrable_withDensity_iff_integrable_smul₀ h.density_meas.aemeasurable]
  simp only [h.identity]
  exact h.integrable (by linarith [le_abs_self t])

theorem finite : IsFiniteMeasure (weighted f) := by
  have i : Integrable (fun _ => (1:ℝ)) (weighted f) := by
    simpa using h.exponential 0 (by norm_num)
  exact (integrable_const_iff.mp i).resolve_left one_ne_zero

theorem transform (t : ℝ) : mgf id (weighted f) t = laplace f (1-t) := by
  rw [mgf,weighted,integral_withDensity_eq_integral_smul₀ h.density_meas.aemeasurable]
  simp only [id_eq,h.identity,laplace]

end HalfLine
end HeightGeometry.Quadrant
