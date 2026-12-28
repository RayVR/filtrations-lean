import WindowSecants
import WindowEnds

/-!
# The primitive of a closed tail

A jump in the rank function causes no difficulty. The two integrals
have the same secants, and both vanish at the positive end.
-/

noncomputable section
open Filter Topology MeasureTheory Set
namespace HeightGeometry.Windows

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Ω → ℝ} (m : Measurable Y) (i : Integrable Y P) (x : ℝ)
local notation "H(" t ")" => (fun w => max (x+Y w) t - t)
local notation "S(" t ")" => (Set.ofPred (fun w => t-x ≤ Y w))
local notation "R(" t ")" => (Measure.real P S(t))

include i in
theorem int_hinge (t : ℝ) : Integrable H(t) P :=
  (((integrable_const _).add i).sup (integrable_const _)).sub (integrable_const _)

private theorem sandwich (a b y : ℝ) (lt : a < b) :
    (b-a)*(if b-x ≤ y then 1 else 0) ≤ (max (x+y) a - a) - (max (x+y) b - b) ∧
    (max (x+y) a - a) - (max (x+y) b - b) ≤ (b-a)*(if a-x ≤ y then 1 else 0) := by
  by_cases hb : b-x ≤ y
  · have ha : a-x ≤ y := by linarith
    rw [ite_eq_left ha,ite_eq_left hb,max_eq_left (by linarith : a ≤ x+y),
      max_eq_left (by linarith : b ≤ x+y)]
    constructor <;> linarith
  rw [ite_eq_right hb,max_eq_right (by linarith : x+y ≤ b)]
  by_cases ha : a-x ≤ y
  · rw [ite_eq_left ha,max_eq_left (by linarith : a ≤ x+y)]
    constructor <;> linarith
  rw [ite_eq_right ha,max_eq_right (by linarith : x+y ≤ a)]
  simp

set_option maxHeartbeats 600000 in
include i m in
theorem hinge_bounds : Bounds (fun t => ∫ w, H(t) w ∂P) (fun t => R(t)) := by
  intro a b lt
  let f (t : ℝ) := (S(t)).indicator (1 : Ω → ℝ)
  have s (t : ℝ) : MeasurableSet S(t) := measurableSet_le measurable_const m
  have j (t : ℝ) : Integrable (fun z => (b-a)*f t z) P :=
    ((integrable_const 1).indicator (s t)).const_mul _
  have k (t : ℝ) : (∫ z, (b-a)*f t z ∂P) = (b-a)*R(t) := by
    unfold f
    rw [integral_const_mul,integral_indicator_one (s t)]
  have l (w : Ω) : (b-a)*f b w ≤ H(a) w - H(b) w ∧
      H(a) w - H(b) w ≤ (b-a)*f a w := by
    simpa only [f,Set.indicator,Set.mem_ofPred_eq,Pi.one_apply] using sandwich x a b (Y w) lt
  change (b-a)*R(b) ≤ (∫ w, H(a) w ∂P) - (∫ w, H(b) w ∂P) ∧
    (∫ w, H(a) w ∂P) - (∫ w, H(b) w ∂P) ≤ (b-a)*R(a)
  rw [← k b,← k a,← integral_sub (int_hinge i x a) (int_hinge i x b)]
  have d : Integrable (fun w => H(a) w - H(b) w) P :=
    (int_hinge i x a).sub (int_hinge i x b)
  exact ⟨integral_mono (j b) d (fun w => (l w).1),integral_mono d (j a) (fun w => (l w).2)⟩

include i in
theorem hinge_end : Tendsto (fun n : ℕ => ∫ w, H((n:ℝ)) w ∂P) atTop (𝓝 0) := by
  rw [← integral_zero Ω ℝ (μ := P)]
  refine tendsto_integral_of_dominated_convergence H(0)
    (fun n => (int_hinge i x n).aestronglyMeasurable) (int_hinge i x 0)
    (fun n => Eventually.of_forall fun w => ?_) (Eventually.of_forall fun w => ?_)
  · rw [Real.norm_eq_abs,abs_le]
    have h : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    simp only [max_def]
    split_ifs <;> constructor <;> linarith
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (x+Y w))] with n hn
  simp [max_eq_right hn]

theorem Bounds.unique {f g d : ℝ → ℝ} (a : Bounds f d) (b : Bounds g d)
    (u : Tendsto (fun n : ℕ => f n) atTop (𝓝 0))
    (v : Tendsto (fun n : ℕ => g n) atTop (𝓝 0)) : f = g := by
  funext t
  have k : (fun n : ℕ => f t - f n) =ᶠ[atTop] (fun n => g t - g n) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)] with n h
    exact (a.integral h).symm.trans (b.integral h)
  have l := (tendsto_const_nhds (x := f t)).sub u
  have r := (tendsto_const_nhds (x := g t)).sub v
  simpa using tendsto_nhds_unique (l.congr' k) r

end HeightGeometry.Windows
