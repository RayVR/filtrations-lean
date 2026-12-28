import TriangleWidth

/-!
# A line with uniform direction across a unit equilateral triangle

The vertices are the origin and two unit vectors separated by
an angle of π/3. Each edge has mean absolute projection 2/π.
-/

noncomputable section
open Real Set MeasureTheory intervalIntegral
namespace HeightGeometry.Tower

theorem projected_unit (a : ℝ) :
    (∫ t in (0:ℝ)..2*π, |cos (t-a)|) = 4 := by
  let f := fun t : ℝ => |cos t|
  have per : Function.Periodic f π := fun x => by simp [f,cos_add_pi]
  have side (x : ℝ) : (∫ t in x..x+π, f t) = 2 := by
    rw [per.intervalIntegral_add_eq x (-(π/2)),show -(π/2)+π = π/2 by ring]
    have eq : (∫ t in -(π/2)..π/2, f t) = ∫ t in -(π/2)..π/2, cos t := by
      apply integral_congr
      rw [uIcc_of_le (by linarith [pi_pos] : -(π/2) ≤ π/2)]
      exact fun _ ht => abs_of_nonneg (cos_nonneg_of_mem_Icc ht)
    rw [eq,integral_cos,sin_pi_div_two,sin_neg,sin_pi_div_two]
    norm_num
  have c : Continuous f := continuous_cos.abs
  change (∫ t in (0:ℝ)..2*π, f (t-a)) = _
  rw [integral_comp_sub_right,show 2*π-a = 0-a+π+π by ring,
    ← integral_add_adjacent_intervals (b := 0-a+π)
      (c.intervalIntegrable _ _) (c.intervalIntegrable _ _),side,side]
  norm_num

theorem circular_width :
    (∫ t in (0:ℝ)..2*π, max (max 0 (cos t)) (cos (t-π/3)) -
      min (min 0 (cos t)) (cos (t-π/3))) / (2*π) = 3/π := by
  let w := fun t => max (max 0 (cos t)) (cos (t-π/3)) - min (min 0 (cos t)) (cos (t-π/3))
  have e (t : ℝ) : 2 * w t = |cos (t-0)| + |cos (t-(-(π/3)))| + |cos (t-π/3)| := by
    have q : cos t - cos (t-π/3) = cos (t-(-(π/3))) := by
      rw [sub_neg_eq_add,cos_sub,cos_add,cos_pi_div_three]
      ring
    rw [show 2 * w t = _ from triple_span 0 (cos t) (cos (t-π/3)),q,zero_sub,abs_neg,
      sub_zero,sub_zero]
  have i (a : ℝ) : IntervalIntegrable (fun t => |cos (t-a)|) volume 0 (2*π) :=
    (show Continuous (fun t => |cos (t-a)|) by fun_prop).intervalIntegrable _ _
  have k : 2 * (∫ t in (0:ℝ)..2*π, w t) = 12 := by
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [e]
    have u : IntervalIntegrable (fun t => |cos (t-0)| + |cos (t-(-(π/3)))|) volume 0 (2*π) :=
      (i _).add (i _)
    rw [intervalIntegral.integral_add u (i _),intervalIntegral.integral_add (i _) (i _),
      projected_unit,projected_unit,projected_unit]
    norm_num
  change (∫ t in (0:ℝ)..2*π, w t) / (2*π) = _
  field_simp
  linarith only [k]

end HeightGeometry.Tower
