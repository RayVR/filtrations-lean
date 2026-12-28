import RankAngles

/-!
# Recovery of the pairing from one step

The zero step forgets the length. With length retained,
the distance between two such steps recovers the full
pairing and hence the metric.
-/

noncomputable section
open MeasureTheory ProbabilityTheory CatZeroCone RealFiltration MetricLattice
  ValuedLattice CompleteMetricLattice Set Filter
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Angles
open FlatLaw
universe u
variable {L : Type u} [CompleteMetricLattice L]
  {U : Type*} [AddCommGroup U] [Module ℝ U]
  (F : U → RealFiltration L)
  (plus : ∀ x y, F (x+y) = F x ∔ F y)
  (times : ∀ (c : ℝ≥0) x, F ((c:ℝ) • x) = c • F x)
variable (one : val (⊤ : L) = 1)
variable (gaussian : ∀ x t, val ((F x).step t) =
  (gaussianReal 0 ⟨‖F x‖^2,sq_nonneg _⟩).real (Ici t))
open Real

omit [AddCommGroup U] [Module ℝ U] in
include gaussian in
theorem half_step {x : U} (hx : 0 < ‖F x‖) : val ((F x).step 0) = 1/2 := by
  rw [gaussian]
  apply normal_half
  intro z
  have e := congrArg (fun v : ℝ≥0 => (v:ℝ)) z
  exact (sq_pos_of_pos hx).ne' e

include times in
theorem normalize {x : U} (hx : 0 < ‖F x‖) :
    F (‖F x‖⁻¹ • x) = NNReal.mk (‖F x‖⁻¹) (by positivity) • F x ∧
    ‖F (‖F x‖⁻¹ • x)‖ = 1 ∧ (F (‖F x‖⁻¹ • x)).step 0 = (F x).step 0 := by
  let c : ℝ≥0 := ⟨‖F x‖⁻¹,by positivity⟩
  have nz : c ≠ 0 := fun e => (inv_ne_zero hx.ne') (congrArg NNReal.toReal e)
  have eq : F (‖F x‖⁻¹ • x) = c • F x := times c x
  refine ⟨eq,?_⟩
  rw [eq,CatZeroCone.norm_smul,step_smul nz,zero_div]
  exact ⟨inv_mul_cancel₀ hx.ne',rfl⟩

include plus times one gaussian

theorem angular_distance {x y : U} (hx : 0 < ‖F x‖) (hy : 0 < ‖F y‖) :
    dist ((F x).step 0) ((F y).step 0) = arccos (⟪F x,F y⟫ / (‖F x‖ * ‖F y‖)) / π := by
  obtain ⟨ex,nx,sx⟩ := normalize F times hx
  obtain ⟨ey,ny,sy⟩ := normalize F times hy
  have h := unit_distance F plus times one gaussian nx ny
  rw [sx,sy,ex,ey,CatZeroCone.inner_smul_left,CatZeroCone.inner_smul_right,
    NNReal.coe_mk,NNReal.coe_mk,
    show ‖F x‖⁻¹ * (‖F y‖⁻¹ * ⟪F x,F y⟫) = ⟪F x,F y⟫ / (‖F x‖ * ‖F y‖) by ring] at h
  exact h

theorem pairing {x y : U} (hx : 0 < ‖F x‖) (hy : 0 < ‖F y‖) :
    ⟪F x,F y⟫ = ‖F x‖ * ‖F y‖ * cos (π * dist ((F x).step 0) ((F y).step 0)) := by
  have lo := CatZeroCone.inner_le_norm_mul_norm (F x) (F (-y))
  rw [negative F plus times,(isOpposite_map_neg F plus y).norm_eq] at lo
  have pos := mul_pos hx hy
  rw [angular_distance F plus times one gaussian hx hy,
    mul_div_cancel₀ _ pi_pos.ne',cos_arccos ((le_div_iff₀ pos).mpr (by linarith only [lo]))
      ((div_le_iff₀ pos).mpr (by rw [one_mul]; exact CatZeroCone.inner_le_norm_mul_norm _ _)),
    mul_div_cancel₀ _ pos.ne']

end HeightGeometry.Angles
