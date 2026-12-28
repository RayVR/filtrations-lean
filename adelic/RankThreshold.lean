import DegreeSupport

/-!
# Independent subspaces at different slopes

For a fixed flag and a price for rank, a step of the flag
maximizes the value of a subspace minus the price of its rank.
The maximizing steps on a grid form one rounded flag. Therefore
the quadratic bound for flags holds even for independent choices.
-/

noncomputable section
open CatZeroCone CatZeroCone.Ultralimit Filter Topology RealFiltration
  MetricLattice Finset
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

variable {L : Type*} [CompleteMetricLattice L]
local notation "U" => (hyperfilter ℕ)
local notation "V" => Ultrapower (RealFiltration L)

theorem zero_threshold (x : RealFiltration L) (A : L) :
    ⟪indicator A,x⟫ ≤ ⟪indicator (x.step 0),x⟫ := by
  rw [inner_indicator_eq_lovasz_val_inf,inner_indicator_eq_lovasz_val_inf]
  apply MeasureTheory.integral_mono (integrable_val_inf_sub ..) (integrable_val_inf_sub ..)
  intro t
  by_cases h : t ≤ 0
  · have le := x.antitone_step h
    simp only [step_zero,ite_eq_left h,inf_top_eq,inf_eq_left.mpr le,sub_self]
    exact sub_nonpos.mpr (val_mono inf_le_left)
  have le := x.antitone_step (not_le.mp h).le
  simp only [step_zero,ite_eq_right h,inf_bot_eq,inf_eq_right.mpr le,sub_le_sub_iff_right]
  exact val_mono inf_le_right

theorem rank_threshold (x : RealFiltration L) (A : L) (c : ℝ) :
    ⟪indicator A,x⟫ - c*val A ≤ ⟪indicator (x.step c),x⟫ - c*val (x.step c) := by
  simpa only [RealFiltration.inner_shift,mean_indicator,step_shift,zero_sub,neg_neg,neg_mul,← sub_eq_add_neg]
    using zero_threshold (x.shift (-c)) A

theorem nearest_grid_steps (x : RealFiltration L) (R : ℕ) :
    ∃ y : RealFiltration L, y.HasIntegerJumps R ∧
      ∀ j ∈ range (2*R), y.step (R-j) = x.step ((R:ℝ)-j-1/2) := by
  let b (k : ℤ) := (k:ℝ)-1/2
  have hb (k : ℤ) : b k ∈ Set.Ioc (k-1 : ℝ) k := by
    unfold b
    constructor <;> linarith
  have bd : (x.truncate R).IsBounded (R:ℝ) := by simpa using x.isBounded_truncate R
  obtain ⟨y,hy,steps,_⟩ := bd.exists_rounding b hb
  refine ⟨y,hy,fun j hj => ?_⟩
  have ceil : ⌈(R:ℝ)-j⌉ = (R:ℤ)-j := by exact_mod_cast Int.ceil_intCast ((R:ℤ)-j)
  rw [steps,ceil,step_truncate]
  have lt : (j:ℝ)+1 ≤ 2*R := by exact_mod_cast (Nat.succ_le_of_lt (mem_range.mp hj))
  unfold b
  push_cast
  split_ifs <;> first | rfl | linarith [Nat.cast_nonneg (α := ℝ) j]

theorem norm_steps {y : RealFiltration L} {R : ℕ} (hy : y.HasIntegerJumps R) :
    ‖y‖^2 = (∑ j ∈ range (2*R), (2*((R:ℝ)-j)-1) * val (y.step (R-j))) +
      (R:ℝ)^2 * val (⊤ : L) := by
  rw [two_mul]
  exact norm_sq_eq_sum hy.step_ceil hy.isBounded

theorem independent_bound (x : RealFiltration L) (R : ℕ) (A : ℕ → L) :
    (∑ j ∈ range (2*R), (2*⟪indicator (A j),x⟫ - (2*((R:ℝ)-j)-1) * val (A j))) ≤
      ‖x‖^2 + 2*R*x.mean + (R:ℝ)^2 * val (⊤ : L) := by
  obtain ⟨y,hy,steps⟩ := nearest_grid_steps x R
  have inner : ⟪y,x⟫ =
      (∑ j ∈ range (2*R), ⟪indicator (y.step (R-j)),x⟫) - R*x.mean := by
    rw [inner_eq_lovasz,hy.lovasz_eq_sum (inner_indicator_bot _),inner_indicator_top]
  have bound (j : ℕ) (hj : j ∈ range (2*R)) :
      2*⟪indicator (A j),x⟫ - (2*((R:ℝ)-j)-1) * val (A j) ≤
      2*⟪indicator (y.step (R-j)),x⟫ - (2*((R:ℝ)-j)-1) * val (y.step (R-j)) := by
    rw [steps j hj]
    linarith only [rank_threshold x (A j) ((R:ℝ)-j-1/2)]
  apply (sum_le_sum bound).trans
  rw [sum_sub_distrib,← Finset.mul_sum]
  linarith only [norm_steps hy,inner,dist_sq_eq y x,sq_nonneg (dist y x)]

end HeightGeometry
