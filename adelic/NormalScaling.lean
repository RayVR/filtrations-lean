import NormalError

/-!
# The normalized error tends to zero

The quadratic bound allows integration with a finite
second moment. The cubic bound gives pointwise convergence.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real Finset
open scoped ENNReal NNReal

namespace HeightGeometry.Mixture

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
  {u v : ℝ}


/-- The total contribution of one marginal after normalization. -/
def totalError (n : ℕ) (r : ℝ) : ℝ := n * error (r / √n)

theorem total_bound (n : ℕ) (r : ℝ) : ‖totalError n r‖ ≤ 4*r^2 := by
  rcases Nat.eq_zero_or_pos n with rfl|pos
  · simp [totalError]; positivity
  have np : 0 < (n:ℝ) := by positivity
  unfold totalError
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg np.le (error_nonneg _))]
  refine (mul_le_mul_of_nonneg_left (error_bound _) np.le).trans_eq ?_
  rw [div_pow,Real.sq_sqrt np.le]
  field_simp

theorem total_limit (r : ℝ) : Tendsto (fun n => totalError n r) atTop (𝓝 0) := by
  have small : Tendsto (fun n : ℕ => |r / √n|) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop r).abs
  have zero : Tendsto (fun n : ℕ => 2*r^2 * |r / √n|) atTop (𝓝 0) := by
    simpa using small.const_mul (2*r^2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds zero
    (.of_forall fun n => mul_nonneg (by positivity) (error_nonneg _)) ?_
  filter_upwards [small.eventually_le_const one_pos,eventually_gt_atTop 0] with n le pos
  have np : 0 < (n:ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left (error_small le) np.le).trans_eq ?_
  rw [pow_succ,sq_abs,div_pow,Real.sq_sqrt np.le]
  field_simp

omit [IsProbabilityMeasure P] in
theorem total_measurable (h : Measurable Y) (n : ℕ) :
    Measurable (fun ω => totalError n (Y ω)) :=
  measurable_const.mul (error_continuous.measurable.comp (h.div_const _))

omit [IsProbabilityMeasure P] in
theorem total_integrable (h : Measurable Y)
    (hi : Integrable (fun ω => Y ω ^ 2) P) (n : ℕ) :
    Integrable (fun ω => totalError n (Y ω)) P :=
  (hi.const_mul 4).mono' (total_measurable h n).aestronglyMeasurable
    (.of_forall fun _ => total_bound n _)

omit [IsProbabilityMeasure P] in
theorem total_int_limit (h : Measurable Y)
    (hi : Integrable (fun ω => Y ω ^ 2) P) :
    Tendsto (fun n => ∫ ω, totalError n (Y ω) ∂P) atTop (𝓝 0) := by
  simpa using tendsto_integral_of_dominated_convergence (f := fun _ => (0:ℝ))
    (fun ω => 4*Y ω ^ 2) (fun n => (total_measurable h n).aestronglyMeasurable)
    (hi.const_mul 4) (fun n => .of_forall fun _ => total_bound n _)
    (.of_forall fun _ => total_limit _)

end HeightGeometry.Mixture
