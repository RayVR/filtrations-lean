import BinaryWidth

/-!
# The left derivative of the mean absolute distance

The formula uses a closed upper tail. The boundary term matters
at atoms, even for one binary site.
-/

noncomputable section
open Filter Topology MeasureTheory Set
namespace HeightGeometry.Tower
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Ω → ℝ} (m : Measurable Y) (i : ∀ t : ℝ, Integrable (fun w => |Y w-t|) P) (t : ℝ)
local notation "width(" s ")" => (∫ w, |Y w - s| ∂P)
local notation "step₀(" n ")" => (1 / ((n:ℝ)+1))

theorem distance_bounds (y t c : ℝ) (l : 0 < c) :
    |(|y-(t-c)| - |y-t|) / c| ≤ 1 := by
  rw [abs_div,abs_of_pos l,div_le_one l,abs_le]
  have a := abs_add_le (y-t) c
  have b := abs_sub (y-t+c) c
  rw [abs_of_pos l] at a
  rw [abs_of_pos l,add_sub_cancel_right] at b
  rw [← sub_add]
  constructor <;> linarith

set_option maxHeartbeats 500000 in
include m i in
theorem absolute_slope :
    Tendsto (fun n : ℕ => (width(t-step₀(n))-width(t)) / step₀(n)) atTop
      (𝓝 (2 * P.real {w | t ≤ Y w} - 1)) := by
  let u (n : ℕ) (w : Ω) := (|Y w-(t-step₀(n))| - |Y w-t|) / step₀(n)
  let S := {w | t ≤ Y w}
  have s : MeasurableSet S := measurableSet_le measurable_const m
  have h (n : ℕ) : (width(t-step₀(n))-width(t))/step₀(n) = ∫ w, u n w ∂P := by
    unfold u
    rw [integral_div,integral_sub (i _) (i _)]
  have k : 2 * P.real S - 1 = ∫ w, 2*S.indicator (1 : Ω → ℝ) w - 1 ∂P := by
    have a : Integrable (fun w => 2*S.indicator (1 : Ω → ℝ) w) P :=
      ((integrable_const (μ := P) (1:ℝ)).indicator s).const_mul (2:ℝ)
    rw [integral_sub a (integrable_const _),integral_const_mul,integral_indicator_one s,
      integral_const,probReal_univ,one_smul]
  simp_rw [h]
  rw [k]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => by unfold u; fun_prop) (integrable_const _) (fun n => ?_)
      (Eventually.of_forall fun w => ?_)
  · exact Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs]
      exact distance_bounds (Y w) _ _ (by positivity)
  apply tendsto_const_nhds.congr'
  by_cases a : t ≤ Y w
  · rw [indicator_of_mem (show w ∈ S from a),Pi.one_apply]
    refine Eventually.of_forall fun n => ?_
    have e : 0 < step₀(n) := by positivity
    dsimp only [u]
    rw [abs_of_nonneg (by linarith : 0 ≤ Y w-(t-step₀(n))),abs_of_nonneg (sub_nonneg.mpr a),
      eq_div_iff e.ne']
    ring
  rw [indicator_of_notMem (show w ∉ S from a)]
  have e := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [e.eventually (eventually_lt_nhds (sub_pos.mpr (not_le.mp a)))] with n hn
  unfold u
  rw [abs_of_nonpos (by linarith : Y w-(t-step₀(n)) ≤ 0),abs_of_nonpos
    (sub_nonpos.mpr (not_le.mp a).le),eq_div_iff (by positivity)]
  ring

end HeightGeometry.Tower
