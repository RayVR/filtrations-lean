import BoundedPart

/-!
# Orthogonality to every probe approximable by bounded jumps

The loss of a pairing against a bounded probe is at most its
jump bound times the squared norm of the input divided by the
cutoff. Passage to the limit gives an exact Pythagorean identity.
-/

noncomputable section
open RealFiltration MetricLattice CatZeroCone CatZeroCone.Ultralimit IsSortingLattice
  Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry
variable {L : Type*} [CompleteMetricLattice L]

private theorem tail_mean (x : RealFiltration L) (R : ℝ≥0) :
    R * (relVal x (x.truncate R) + relVal (x.truncate R) x) ≤ ‖x‖ ^ 2 := by
  let u : RealFiltration L := RealFiltration.const R
  let l : RealFiltration L := RealFiltration.const (-R)
  have h : l ≤ u := const_mono (neg_le_self R.coe_nonneg)
  have cap (c : ℝ) (z : RealFiltration L) (hz : ‖z‖^2 ≤ ‖x‖^2 + ‖(RealFiltration.const c : RealFiltration L)‖^2) :
      2 * c * (z.mean - (RealFiltration.const c : RealFiltration L).mean) ≤ ‖x‖^2 := by
    have nn := sq_nonneg (dist z (RealFiltration.const c))
    rw [dist_sq_eq,inner_const_right] at nn
    have same := (CatZeroCone.inner_self (RealFiltration.const c : RealFiltration L)).symm.trans
      (inner_const_right _ _)
    linarith only [hz,nn,same]
  have bound (w : RealFiltration L) :
      ‖x ⊓ w‖ ^ 2 + ‖x ⊔ w‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖w‖ ^ 2 := by
    simpa only [inf_idem,sup_idem,CatZeroCone.norm_def] using sort x 0 w 0
  have up := cap R (x ⊔ u) ((le_add_of_nonneg_left (sq_nonneg _)).trans (bound u))
  have lo := cap (-R) (x ⊓ l) ((le_add_of_nonneg_right (sq_nonneg _)).trans (bound l))
  have one := mean_sup_add_mean_inf x u
  have two := mean_sup_add_mean_inf (x ⊓ u) l
  rw [inf_assoc,inf_eq_right.mpr h] at two
  have meet : x ⊓ x.truncate R = x ⊓ u := by
    change x ⊓ (x ⊓ u ⊔ l) = x ⊓ u
    order
  rw [relVal,relVal,inf_comm (x.truncate R),meet]
  simp only [val_eq_mean]
  change (R:ℝ) * (x.mean - (x ⊓ u).mean + ((x ⊓ u ⊔ l).mean - (x ⊓ u).mean)) ≤ _
  change 2 * (R:ℝ) * ((x ⊔ u).mean - u.mean) ≤ _ at up
  change 2 * -(R:ℝ) * ((x ⊓ l).mean - l.mean) ≤ _ at lo
  linarith only [up,lo,congrArg ((R:ℝ) * ·) one,congrArg ((R:ℝ) * ·) two]

private theorem cap_pair (x z : RealFiltration L) (R T : ℝ≥0) (small : z.IsBounded T) :
    R * |⟪z,x⟫ - ⟪z,x.truncate R⟫| ≤ T * ‖x‖ ^ 2 := by
  have upper := small.inner_sub_inner_le x (x.truncate R)
  have lower := small.inner_sub_inner_le (x.truncate R) x
  rw [add_comm (relVal _ _),← neg_sub] at lower
  have both := abs_le.mpr ⟨neg_le.mp lower,upper⟩
  exact (mul_le_mul_of_nonneg_left both R.coe_nonneg).trans
    ((mul_left_comm ..).trans_le (mul_le_mul_of_nonneg_left (tail_mean x R) T.coe_nonneg))

variable (x z : Ultrapower (RealFiltration L))

/-- This bound is uniform across all representatives. -/
theorem truncate_pair_error (R T : ℝ≥0) :
    R * |⟪z.truncate T,x⟫ - ⟪z.truncate T,x.truncate R⟫| ≤ T * ‖x‖ ^ 2 := by
  have left := z.represents_out.truncate T
  have lim := ((left.tendsto_inner x.represents_out).sub
    (left.tendsto_inner (x.represents_out.truncate R))).abs
  exact le_of_tendsto_of_tendsto' (lim.const_mul (R:ℝ))
    ((x.represents_out.tendsto_norm.pow 2).const_mul (T:ℝ))
    fun n => cap_pair _ _ _ _ ((z.out n).isBounded_truncate T)

private theorem inner_at_cap (T : ℝ≥0) :
    ⟪z.truncate T,x⟫ = ⟪z.truncate T,boundedPart x⟫ := by
  have cont : Continuous (fun y : Ultrapower (RealFiltration L) => ⟪z.truncate T,y⟫) := by fun_prop
  have lim := ((cont.tendsto _).comp (tendsto_boundedPart x))
  have low := (tendsto_const_nhds (x := ⟪z.truncate T,x⟫) |>.sub lim).abs
  refine sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _)))
  refine le_of_tendsto_of_tendsto low (tendsto_const_div_atTop_nhds_zero_nat (T * ‖x‖ ^ 2)) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n),mul_comm]
  simpa only [NNReal.coe_natCast] using! truncate_pair_error x z n T

/-- A probe approximable by bounded jumps sees the full pairing. -/
theorem boundedPart_pairing (tail : boundedPart z = z) : ⟪z,x⟫ = ⟪z,boundedPart x⟫ := by
  have a : Continuous (fun y : Ultrapower (RealFiltration L) => ⟪y,x⟫) := by fun_prop
  have b : Continuous (fun y : Ultrapower (RealFiltration L) => ⟪y,boundedPart x⟫) := by fun_prop
  have lim := (boundedPart_eq_iff z).mp tail
  exact tendsto_nhds_unique_of_eventuallyEq ((a.tendsto _).comp lim)
    ((b.tendsto _).comp lim) (Eventually.of_forall fun n => inner_at_cap x z n)

/-- The squared distance to any such probe is the sum of two
squares. In particular the limit is the unique nearest point. -/
theorem boundedPart_pythagoras (tail : boundedPart z = z) :
    dist x z ^ 2 = dist x (boundedPart x) ^ 2 + dist (boundedPart x) z ^ 2 := by
  have self := boundedPart_pairing x (boundedPart x) (boundedPart_fixed x)
  rw [inner_self,CatZeroCone.inner_comm] at self
  simp only [CatZeroCone.dist_sq_eq]
  rw [self,CatZeroCone.inner_comm x z,boundedPart_pairing x z tail,CatZeroCone.inner_comm z]
  ring

end JetGeometry
