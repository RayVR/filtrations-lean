import AngleBound

/-!
# Continuity of positive steps in a Gaussian model

Let the angle decrease to zero in the rank estimate. The join
of the steps strictly above a positive level has full rank in
the step at that level. Consequently every sufficiently small
positive rank occurs on a single fixed profile.
-/

noncomputable section
open RealFiltration CatZeroCone CatZeroCone.Ultralimit MetricLattice
  Filter Topology Discrete Discrete.PartitionProfile ValuedModule
open scoped NNReal RealInnerProductSpace
open CompleteMetricLattice

namespace JetGeometry
variable {K : Type} [Field K] (G : GaussianModel K) (u : PartitionProfile)
local notation "f" => G.filtration u
local notation "X" => Symmetry.copy 0 • (G.filtration u)
local notation "Y" => Symmetry.copy 1 • (G.filtration u)

theorem positive_step_right {a : ℝ} (ha : 0 < a) :
    (⨆ b ∈ Set.Ioi a, (f).step b) = (f).step a := by
  let z := ⨆ b ∈ Set.Ioi a, (f).step b
  have le : z ≤ (f).step a :=
    iSup₂_le fun _ hb => (f).antitone_step (Set.mem_Ioi.mp hb).le
  apply eq_of_le_of_val_le le
  have h {b : ℝ} (hb : b < a) : 2 * val ((f).step a) ≤ val ((f).step b) + val z := by
    have lim := ((step_rank_tendsto_zero f).const_add (val ((f).step b))).add_const (val z)
    rw [add_zero] at lim
    refine ge_of_tendsto lim ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
    obtain ⟨c,hc,ineq⟩ := angle_bound G u ha hb hr
    exact ineq.trans (add_le_add_right (val_mono (le_biSup (f).step
      (show c ∈ Set.Ioi a from hc))) _)
  have lim := ((continuous_val.tendsto _).comp ((f).continuousWithinAt_step a)).add_const (val z)
  have bound : 2 * val ((f).step a) ≤ val ((f).step a) + val z := by
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with b (hb : b < a)
    exact h hb
  linarith only [bound]

/-- The steps are continuous in the rank metric at every positive level. -/
theorem positive_step_continuous {a : ℝ} (ha : 0 < a) : ContinuousAt (f).step a := by
  refine continuousAt_iff_continuous_left'_right'.mpr
    ⟨(f).continuousWithinAt_step _,?_⟩
  have lim := (f).tendsto_step_nhdsGT a
  rw [positive_step_right G u ha] at lim
  exact lim

theorem positive_rank (ne : f ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ 0 < val ((f).step a) := by
  by_contra! h
  apply ne
  have le : f ≤ RealFiltration.const 0 := le_const_iff.mpr fun a ha =>
    (eq_of_le_of_val_le bot_le ((h a ha).trans_eq val_bot.symm)).symm
  rw [const_zero] at le
  exact eq_of_le_of_mean_le le (by rw [mean_zero,rotation_mean])

/-- One profile realizes an interval of ranks that reaches zero. -/
theorem rank_interval (ne : f ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Set.Ioc 0 r, ∃ a : ℝ, 0 < a ∧ val ((f).step a) = t := by
  obtain ⟨b,hb,pos⟩ := positive_rank G u ne
  refine ⟨_,pos,?_⟩
  rintro t ⟨ht,le⟩
  obtain ⟨c,high,small⟩ := ((eventually_ge_atTop b).and
    ((step_rank_tendsto_zero f).eventually_lt_const ht)).exists
  have cont : ContinuousOn (fun a => val ((f).step a)) (Set.Icc b c) :=
    fun _ ha => (continuous_val.continuousAt.comp
      (positive_step_continuous G u (hb.trans_le ha.1))).continuousWithinAt
  obtain ⟨a,ha,eq⟩ := intermediate_value_Icc' high cont
    (show t ∈ Set.Icc (val ((f).step c)) (val ((f).step b)) from ⟨small.le,le⟩)
  exact ⟨a,hb.trans_le ha.1,eq⟩

end JetGeometry
