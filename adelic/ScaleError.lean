import MeanScale

/-!
# How one mean controls the upper comparison constant

For any nonnegative scale of second moment one, its mean
maximum with one is at most 5/4. A sharper bound uses the
known mean and becomes an equality at mean one.
-/

noncomputable section
open MeasureTheory Filter NumberField
namespace HeightGeometry.Cuts
open Tower

open scoped NNReal
variable (ρ : ProbabilityMeasure ℝ≥0)
local notation "μ" => (ρ : Measure ℝ≥0)
local notation "s(" v ")" => (Real.sqrt (v:ℝ))
local notation "r" => (∫ v : ℝ≥0, s(v) ∂ρ)
local notation "e₀" => (∫ v : ℝ≥0, max 1 s(v) ∂ρ)

variable (i : Integrable (fun v : ℝ≥0 => (v:ℝ)) ρ)
  (m : (∫ v : ℝ≥0, (v:ℝ) ∂ρ) = 1)
local notation "D" => (∫ v : ℝ≥0, |s(v)-1| ∂ρ)

include i in
theorem max_formula : e₀ = (1+r+D)/2 := by
  have j := root_integrable i
  have h (v : ℝ≥0) : max 1 s(v) = (1 + s(v) + |s(v)-1|)/2 := by
    rcases le_total 1 s(v) with l|l
    · rw [max_eq_right l,abs_of_nonneg (sub_nonneg.mpr l)]
      ring
    rw [max_eq_left l,abs_of_nonpos (sub_nonpos.mpr l)]
    ring
  have a : Integrable (fun v : ℝ≥0 => 1 + s(v)) μ := (integrable_const _).add j
  have b : Integrable (fun v : ℝ≥0 => |s(v)-1|) μ := (j.sub (integrable_const 1)).abs
  simp_rw [h]
  rw [integral_div,integral_add a b,integral_add (integrable_const _) j,integral_const,
    probReal_univ,one_smul]

include i m in
theorem mean_error : D^2 ≤ 2*(1-r) := by
  have j := root_integrable i
  have b : Integrable (fun v : ℝ≥0 => |s(v)-1|) μ := (j.sub (integrable_const 1)).abs
  let q := fun v : ℝ≥0 => (v:ℝ) - 2*s(v) + 1
  have l : Integrable (fun v : ℝ≥0 => (v:ℝ)-2*s(v)) μ := i.sub (j.const_mul _)
  have k : Integrable q μ := l.add (integrable_const _)
  have u : Integrable (fun v : ℝ≥0 => q v - 2*D*|s(v)-1|) μ := k.sub (b.const_mul _)
  have h : 0 ≤ ∫ v : ℝ≥0, q v - 2*D*|s(v)-1| + D^2 ∂ρ := by
    refine integral_nonneg (fun v => ?_)
    have a : q v = |s(v)-1|^2 := by
      rw [sq_abs,sub_sq,Real.sq_sqrt v.coe_nonneg]
      unfold q
      ring
    rw [a,Pi.zero_apply]
    nlinarith only [sq_nonneg (|s(v)-1| - D)]
  rw [integral_add u (integrable_const _),integral_sub k (b.const_mul _),
    integral_const_mul,integral_const,probReal_univ,one_smul] at h
  unfold q at h
  rw [integral_add l (integrable_const _),integral_sub i (j.const_mul _),
    integral_const_mul,integral_const,probReal_univ,one_smul,m] at h
  linarith only [h]

include i m in
theorem upper_scale :
    e₀ ≤ (1+r+Real.sqrt (2*(1-r)))/2 ∧ (1+r+Real.sqrt (2*(1-r)))/2 ≤ 5/4 := by
  have b := mean_error ρ i m
  have t := Real.sq_sqrt ((sq_nonneg _).trans b)
  constructor
  · rw [max_formula ρ i]
    have y : D ≤ Real.sqrt (2*(1-r)) :=
      le_of_sq_le_sq (b.trans_eq t.symm) (Real.sqrt_nonneg _)
    linarith only [y]
  nlinarith only [t,sq_nonneg (Real.sqrt (2*(1-r)) - 1)]

end HeightGeometry.Cuts
