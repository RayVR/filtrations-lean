import ShearDecay

/-!
# Differentiation of an integral over a moving half-line

A change in the tilt contributes one power of the
difference variable r. Only continuity of the original
function is necessary.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped NNReal ENNReal

namespace HeightGeometry.Lines

variable {F G : ℝ → ℝ → ℝ} {C D a b t : ℝ}


theorem translate (f : ℝ → ℝ) (s d : ℝ) :
    (∫ x in Iic s, f (x+d)) = ∫ x in Iic (s+d), f x := by
  rw [← integral_indicator measurableSet_Iic,← integral_indicator measurableSet_Iic,
    ← integral_add_right_eq_self ((Iic (s+d)).indicator f) d]
  apply integral_congr_ae
  exact .of_forall fun x => by simp [indicator]

theorem primitive {f : ℝ → ℝ} (c : Continuous f)
    (hi : ∀ u, IntegrableOn f (Iic u)) (s : ℝ) :
    HasDerivAt (fun u => ∫ v in Iic u, f v) (f s) s := by
  have der := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable (μ := volume) s s)
    (c.stronglyMeasurableAtFilter volume _) c.continuousAt
  refine (der.add_const (∫ v in Iic s, f v)).congr_of_eventuallyEq (.of_forall fun u => ?_)
  dsimp only
  rw [← intervalIntegral.integral_Iic_sub_Iic (hi s) (hi u),sub_add_cancel]

namespace Decays
variable (h : Decays F C)
include h

theorem primitive_int (n : ℕ) (r s : ℝ) :
    IntegrableOn (fun u => r^n * F u r) (Iic s) := by
  have c : Continuous (fun u => r^n * F u r) :=
    continuous_const.mul (h.continuous continuous_id' continuous_const)
  refine ((integrableOn_exp_mul_Iic one_pos s).integrable.const_mul
    (|r|^n * exp (C-|r|/2))).mono' c.aestronglyMeasurable (.of_forall fun u => ?_)
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_pow,abs_of_nonneg (h.2 _ _).1,
    mul_assoc,← exp_add,one_mul,show C-|r|/2+u=u+C-|r|/2 by ring]
  exact mul_le_mul_of_nonneg_left (h.2 _ _).2 (by positivity)

theorem moving (n : ℕ) (r s t : ℝ) :
    HasDerivAt (fun w => ∫ u in Iic s, r^n * F (u+w*r) r) (r^(n+1)*F (s+t*r) r) t := by
  let f (u : ℝ) := r^n * F u r
  have cf : Continuous f := continuous_const.mul (h.continuous continuous_id' continuous_const)
  have dl : HasDerivAt (fun w : ℝ => s+w*r) r t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const r).const_add s
  have der := (primitive cf (h.primitive_int n r) (s+t*r)).comp t dl
  rw [show r^(n+1)*F (s+t*r) r = f (s+t*r)*r by unfold f; ring]
  exact der.congr_of_eventuallyEq (.of_forall fun w => translate f s (w*r))

end Decays
end HeightGeometry.Lines
