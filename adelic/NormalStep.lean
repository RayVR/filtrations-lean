import PairLimit

/-!
# Recover a Gaussian half-line from a layer of depth one

The difference of two maxima after a large dilation
converges to an indicator. Its value at the boundary
gives a closed half-line, even at variance zero.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal

namespace HeightGeometry.Lines
variable (q : ℝ≥0) (u v : ℝ)
local notation "γ" => gaussianReal 0 q


theorem max_int (r : ℝ) :
    Integrable (fun z => max (r*(u+z)) v) γ := by
  have hi : Integrable (fun z => z) γ :=
    (memLp_id_gaussianReal 1).integrable (by simp)
  exact (((integrable_const u).add hi).const_mul r).sup (integrable_const _)

theorem max_scale (r : ℝ) :
    normalMax (NNReal.mk (r^2) (sq_nonneg _)*q) (r*u) v = ∫ z, max (r*(u+z)) v ∂γ := by
  have h := gaussianReal_map_const_mul (μ := 0) (v := q) r
  rw [mul_zero] at h
  rw [normalMax,← h,integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_add]

theorem layer_reference {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (m : Measurable Y) (i : Integrable Y P) :
    Tendsto (fun n : ℕ => 1 + ((∫ z, max (n*(u+Y z)) (-1) ∂P) -
      ∫ z, max (n*(u+Y z)) 0 ∂P)) atTop (𝓝 (P.real {z | -u ≤ Y z})) := by
  let F (n : ℕ) (z : Ω) := 1+(max (n*(u+Y z)) (-1)-max (n*(u+Y z)) 0)
  have hi (n v : ℝ) : Integrable (fun z => max (n*(u+Y z)) v) P :=
    (((integrable_const u).add i).const_mul n).sup (integrable_const v)
  have val (n : ℕ) :
      1+ ((∫ z, max (n*(u+Y z)) (-1) ∂P) -
        ∫ z, max (n*(u+Y z)) 0 ∂P) = ∫ z, F n z ∂P := by
    unfold F
    rw [integral_add (g := fun z => max (n*(u+Y z)) (-1)-max (n*(u+Y z)) 0)
      (integrable_const _) ((hi n (-1)).sub (hi n 0)),
      integral_sub (hi n (-1)) (hi n 0),integral_const,probReal_univ,one_smul]
  simp_rw [val]
  let S := {z | -u ≤ Y z}
  have e : MeasurableSet S := measurableSet_le measurable_const m
  rw [← integral_indicator_one e]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => by unfold F; fun_prop) (integrable_const _) (fun n => ?_) ?_
  · refine .of_forall fun z => ?_
    rw [Real.norm_eq_abs]
    unfold F
    rw [abs_le]
    simp only [max_def]
    split_ifs <;> constructor <;> linarith
  refine .of_forall fun z => ?_
  by_cases h : -u ≤ Y z
  · rw [Set.indicator_of_mem (show z ∈ S from h),Pi.one_apply]
    apply tendsto_const_nhds.congr
    intro n
    have nonneg := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (show 0 ≤ u+Y z by linarith)
    simp [F,max_eq_left nonneg,max_eq_left (show (-1:ℝ) ≤ n*(u+Y z) by linarith)]
  rw [Set.indicator_of_notMem (show z ∉ S from h)]
  apply tendsto_const_nhds.congr'
  have lim := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const_of_neg
    (show u+Y z < 0 by linarith)
  filter_upwards [lim.eventually (eventually_le_atBot (-1))] with n le
  simp [F,max_eq_right le,max_eq_right (show (n:ℝ)*(u+Y z) ≤ 0 by linarith)]

theorem layer_limit :
    Tendsto (fun n : ℕ => 1 +
        (normalMax (NNReal.mk ((n:ℝ)^2) (sq_nonneg _)*q) (n*u) (-1) -
         normalMax (NNReal.mk ((n:ℝ)^2) (sq_nonneg _)*q) (n*u) 0))
      atTop (𝓝 ((γ).real {z | -u ≤ z})) := by
  simp_rw [max_scale]
  exact layer_reference u measurable_id ((memLp_id_gaussianReal 1).integrable (by simp))

end HeightGeometry.Lines
