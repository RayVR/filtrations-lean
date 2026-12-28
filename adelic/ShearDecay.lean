import Mathlib

/-!
# Exponential decay on lines and half-planes

Use the mean shift s and the difference r. A tilt t in
the open interval from minus one half to one half leaves
exponential decay in r. This controls every polynomial moment.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped NNReal ENNReal

namespace HeightGeometry.Lines

variable {F G : ℝ → ℝ → ℝ} {C D a b t : ℝ}


theorem decay_int (ha : 0 < a) (n : ℕ) :
    Integrable (fun r : ℝ => |r|^n * exp (-a*|r|)) := by
  have hi : IntegrableOn (fun x : ℝ => x^n * exp (-a*x)) (Ioi 0) := by
    simpa only [Real.rpow_natCast,rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow
        (show (-1:ℝ) < n by exact_mod_cast (show (-1:ℤ) < n by omega)) one_pos ha)
  rw [← integrableOn_univ,← Iic_union_Ioi (a := (0:ℝ)),integrableOn_union]
  constructor
  · have hj : IntegrableOn (fun x : ℝ => x^n * exp (-a*x)) (Ioi (-0)) := by rwa [neg_zero]
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    refine hj.comp_neg_Iio.congr_fun ?_ measurableSet_Iio
    intro x hx
    dsimp only
    rw [abs_of_neg (show x < 0 from hx)]
  refine hi.congr_fun ?_ measurableSet_Ioi
  intro x hx
  dsimp only
  rw [abs_of_pos (show 0 < x from hx)]

/-- The bound that follows from the two singleton values. -/
def Decays (F : ℝ → ℝ → ℝ) (C : ℝ) : Prop :=
  Continuous (Function.uncurry F) ∧
  ∀ s r, 0 ≤ F s r ∧ F s r ≤ exp (s+C-|r|/2)

namespace Decays
variable (h : Decays F C)
include h

theorem continuous {T : Type*} [TopologicalSpace T] {u v : T → ℝ}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun x => F (u x) (v x)) :=
  h.1.comp (hu.prodMk hv)

theorem power_bound (s r : ℝ) (n : ℕ) (le : |t| ≤ 1/2-a) :
    ‖r^n * F (s+t*r) r‖ ≤ exp (s+C) * (|r|^n*exp (-a*|r|)) := by
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_pow,abs_of_nonneg (h.2 _ _).1,
    mul_left_comm,← exp_add]
  refine mul_le_mul_of_nonneg_left ((h.2 _ _).2.trans (exp_le_exp.mpr ?_)) (by positivity)
  have bound : t*r ≤ (1/2-a)*|r| := (le_abs_self (t*r)).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right le (abs_nonneg r))
  linarith only [bound]

theorem power_int (s : ℝ) (n : ℕ) (ht : |t| < 1/2) :
    Integrable (fun r : ℝ => r^n * F (s+t*r) r) := by
  have hf : Continuous (fun r => r^n * F (s+t*r) r) :=
    (continuous_id'.pow n).mul (h.continuous (by fun_prop) continuous_id')
  exact ((decay_int (sub_pos.mpr ht) n).const_mul (exp (s+C))).mono'
    hf.aestronglyMeasurable (.of_forall fun r => h.power_bound s r n (by linarith))

theorem halfplane (s : ℝ) (n : ℕ) (ht : |t| < 1/2) :
    Integrable (Function.uncurry (fun u r : ℝ => r^n * F (u+t*r) r))
      ((volume.restrict (Iic s)).prod volume) := by
  have line : IntegrableOn (fun x : ℝ => exp (x+C)) (Iic s) := by
    simp_rw [exp_add]
    simpa only [one_mul] using! ((integrableOn_exp_mul_Iic one_pos s).integrable.mul_const
      (exp C))
  have cont : Continuous (Function.uncurry (fun u r : ℝ => r^n * F (u+t*r) r)) :=
    (continuous_snd.pow n).mul (h.continuous (continuous_fst.add
      (continuous_const.mul continuous_snd)) continuous_snd)
  exact (line.integrable.mul_prod (decay_int (sub_pos.mpr ht) n)).mono'
    cont.aestronglyMeasurable (.of_forall fun p => h.power_bound p.1 p.2 n (by linarith))

end Decays
end HeightGeometry.Lines
