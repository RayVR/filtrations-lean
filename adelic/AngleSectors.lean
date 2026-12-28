import AngleDoubling
import NormalPlane
import NormalHalf

/-!
# The angular measure of a Gaussian sector

A sector records a change from a nonnegative projection to
a negative one. Its measure depends only on the difference
of the angles. Cut a half plane at any angle to obtain the
reflection identity. Bisect a sector to obtain doubling.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal

namespace HeightGeometry.Angles

def sector (s t : ℝ) := {z : ℝ × ℝ | 0 ≤ ray s z ∧ ray t z < 0}

def mass (t : ℝ) := plane.real (sector 0 t)

theorem unit_law (s : ℝ) : plane.map (ray s) = gaussianReal 0 1 := by
  have eq := proj_ray s s 1 0 1 (by simp)
  simpa using eq

theorem rotation (s t : ℝ) : plane.real (sector s t) = mass (t-s) := by
  apply cross_equal (meas_ray s) (meas_ray t) (meas_ray 0) (meas_ray (t-s))
  intro a b
  let q : ℝ≥0 := ⟨(a*cos s+b*cos t)^2+(a*sin s+b*sin t)^2,by positivity⟩
  have eq : (q:ℝ) = a^2+b^2+2*a*b*cos (t-s) := by
    change (a*cos s+b*cos t)^2+(a*sin s+b*sin t)^2 = _
    rw [cos_sub]
    linear_combination a^2 * (sin_sq_add_cos_sq s) + b^2 * (sin_sq_add_cos_sq t)
  rw [proj_ray _ _ a b q eq,proj_ray _ _ a b q (by rwa [sub_zero])]

theorem split_sector {a b c : ℝ}
    (eq : sector a c =ᵐ[plane] sector a b ∪ sector b c) :
    mass (c-a) = mass (b-a) + mass (c-b) := by
  have sep : Disjoint (sector a b) (sector b c) :=
    Set.disjoint_left.mpr fun _ h h' => h.2.not_ge h'.1
  have ms : MeasurableSet (sector b c) :=
    (measurableSet_le measurable_const (meas_ray b)).inter
      (measurableSet_lt (meas_ray c) measurable_const)
  rw [← rotation,measureReal_congr eq,measureReal_union sep ms,rotation,rotation]

theorem flip (z : ℝ × ℝ) : ray π z = -ray 0 z := by simp [ray]

theorem full_half : mass π = 1/2 := by
  have eq : sector 0 π =ᵐ[plane] {z | 0 ≤ ray 0 z} := by
    filter_upwards [avoid_zero (meas_ray 0) (unit_law 0) one_ne_zero] with z nz
    change (0 ≤ ray 0 z ∧ ray π z < 0) ↔ 0 ≤ ray 0 z
    rw [flip]
    exact ⟨And.left,fun h => ⟨h,neg_neg_of_pos (lt_of_le_of_ne h nz.symm)⟩⟩
  exact (measureReal_congr eq).trans (half (meas_ray 0) (unit_law 0) one_ne_zero)

theorem reflect_mass (t : ℝ) : mass t + mass (π-t) = 1/2 := by
  have eq : sector 0 π =ᵐ[plane] sector 0 t ∪ sector t π := by
    filter_upwards [avoid_zero (meas_ray 0) (unit_law 0) one_ne_zero] with z nz
    change (0 ≤ ray 0 z ∧ ray π z < 0) ↔
      (0 ≤ ray 0 z ∧ ray t z < 0) ∨ (0 ≤ ray t z ∧ ray π z < 0)
    rw [flip,neg_lt_zero]
    rcases nz.lt_or_gt with hn|hp
    · simp [hn.not_ge,hn.not_gt]
    simp [hp.le,hp,lt_or_ge]
  simpa only [sub_zero,full_half] using (split_sector eq).symm

theorem double_mass (t : ℝ) (ht : t ∈ Ico 0 (π/2)) : mass (2*t) = 2 * mass t := by
  have pos := cos_pos_of_mem_Ioo (x := t) ⟨by linarith [ht.1,pi_pos],ht.2⟩
  have eq : sector (-t) t =ᵐ[plane] sector (-t) 0 ∪ sector 0 t := by
    refine .of_forall fun z => ?_
    have mid : ray (-t) z + ray t z = 2*cos t * ray 0 z := by
      simp only [ray,cos_neg,sin_neg,cos_zero,sin_zero]
      ring
    change (0 ≤ ray (-t) z ∧ ray t z < 0) ↔
      (0 ≤ ray (-t) z ∧ ray 0 z < 0) ∨ (0 ≤ ray 0 z ∧ ray t z < 0)
    constructor
    · rintro ⟨l,r⟩
      exact (lt_or_ge (ray 0 z) 0).imp (fun h => ⟨l,h⟩) (fun h => ⟨h,r⟩)
    rintro (⟨l,r⟩|⟨l,r⟩)
    · exact ⟨l,by linarith [mul_neg_of_pos_of_neg (show 0 < 2*cos t by positivity) r]⟩
    exact ⟨by linarith [mul_nonneg (show 0 ≤ 2*cos t by positivity) l],r⟩
  simpa only [sub_neg_eq_add,sub_zero,zero_add,← two_mul] using split_sector eq

theorem mass_exact (t : ℝ) (ht : t ∈ Icc 0 π) : mass t = t / (2*π) :=
  forced mass (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
    (fun s _ => reflect_mass s) double_mass t ht

end HeightGeometry.Angles
