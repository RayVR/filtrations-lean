import Lib.ValuedLattice.RealFiltration.Inner

/-!
# Convergence of steps with fixed marginal laws

If two sequences have the same step dimensions as a fixed
filtration and approach one another in the cone, their
steps approach one another at every threshold. A lower
threshold handles atoms by left continuity.
-/

noncomputable section
open MetricLattice RealFiltration CatZeroCone ValuedLattice CompleteMetricLattice
  Set Filter Topology
namespace HeightGeometry.Frame
variable {L : Type*} [CompleteMetricLattice L] (one : val (⊤ : L) = 1)

include one

theorem relVal_bound (x y : RealFiltration L) : relVal x y ≤ dist x y := by
  have k := CatZeroCone.inner_sub_inner_le (RealFiltration.const 1) x (x ⊓ y)
  rw [CatZeroCone.inner_comm,CatZeroCone.inner_comm _ (x ⊓ y),inner_const_right,
    inner_const_right,norm_const,one,Real.sqrt_one,abs_one,one_mul,one_mul,one_mul,one_mul] at k
  rw [relVal,val_eq_mean,val_eq_mean]
  have e := IsSortingLattice.dist_inf_le x x x y
  rw [inf_idem,dist_self,zero_add] at e
  exact k.trans e

theorem threshold_stability (x : RealFiltration L) (a b : ℕ → RealFiltration L)
    (u : ∀ n t, val ((a n).step t) = val (x.step t))
    (v : ∀ n t, val ((b n).step t) = val (x.step t))
    (lim : Tendsto (fun n => dist (a n) (b n)) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => dist ((a n).step t) ((b n).step t)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε h
  obtain ⟨s,l,k⟩ := (eventually_mem_nhdsWithin.and
    ((x.continuousWithinAt_step t).eventually
      (Metric.ball_mem_nhds (x.step t) (by positivity : 0 < ε/4)))).exists
  have lt : s < t := l
  have e : dist (x.step s) (x.step t) < ε/4 := k
  rw [MetricLattice.dist_eq,sup_eq_left.mpr (x.antitone_step lt.le),
    inf_eq_right.mpr (x.antitone_step lt.le)] at e
  filter_upwards [lim.eventually (eventually_lt_nhds
    (mul_pos (by positivity : 0 < ε/4) (sub_pos.mpr lt)))] with n r
  have small := lt_of_mul_lt_mul_right (((relVal_step_mul_le (a n) (b n) lt.le).trans
    (relVal_bound one _ _)).trans_lt r) (sub_pos.mpr lt).le
  have p := relVal_triangle ((a n).step t) ((b n).step s) ((b n).step t)
  simp only [relVal,inf_eq_right.mpr ((b n).antitone_step lt.le),u,v] at p small
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_eq_relVal_add_relVal,
    relVal,relVal,inf_comm ((b n).step t),u,v]
  linarith only [p,small,e]

end HeightGeometry.Frame
