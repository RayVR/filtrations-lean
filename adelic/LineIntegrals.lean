import Mathlib

/-!
# Two integrals on the line

The lesser of two exponentials has a finite integral if
their rates have opposite signs. A translate of a function
with two finite limits has a prescribed integral difference
when the errors at the two ends are integrable.
-/

noncomputable section
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal

namespace HeightGeometry.Lines

variable {a b : ℝ}


/-- The two exponents coincide at A minus B when a plus b is one. -/
def peak (a b A B r : ℝ) : ℝ := min (exp (A-b*r)) (exp (B+a*r))

theorem peak_int (ha : 0 < a) (hb : 0 < b) (A B : ℝ) :
    Integrable (peak a b A B) := by
  have meas : Measurable (peak a b A B) := by unfold peak; fun_prop
  rw [← integrableOn_univ,← Iic_union_Ioi (a := (0:ℝ)),integrableOn_union]
  constructor
  · refine ((integrableOn_exp_mul_Iic ha 0).integrable.const_mul (exp B)).mono'
      meas.aestronglyMeasurable (.of_forall fun r => ?_)
    rw [← exp_add,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ peak a b A B r from
      le_min (exp_pos _).le (exp_pos _).le)]
    exact min_le_right _ _
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).integrable.const_mul (exp A)).mono'
    meas.aestronglyMeasurable (.of_forall fun r => ?_)
  rw [← exp_add,neg_mul,← sub_eq_add_neg,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ peak a b A B r from le_min (exp_pos _).le (exp_pos _).le)]
  exact min_le_left _ _

theorem peak_value (ha : 0 < a) (hb : 0 < b) (sum : a+b=1) (A B : ℝ) :
    (∫ r, peak a b A B r) = exp (a*A+b*B)/(a*b) := by
  have left : EqOn (peak a b A B) (fun r => exp B*exp (a*r)) (Iic (A-B)) := by
    intro r h
    dsimp only
    rw [peak,← exp_add,min_eq_right (exp_le_exp.mpr ?_)]
    change r ≤ A-B at h
    linarith only [h,congrArg (· * r) sum]
  have right : EqOn (peak a b A B) (fun r => exp A*exp (-b*r)) (Ioi (A-B)) := by
    intro r h
    dsimp only
    rw [peak,← exp_add,neg_mul,← sub_eq_add_neg,min_eq_left (exp_le_exp.mpr ?_)]
    change A-B < r at h
    linarith only [h,congrArg (· * r) sum]
  rw [← integral_add_compl (s := Iic (A-B)) measurableSet_Iic (peak_int ha hb A B),
    compl_Iic,setIntegral_congr_fun measurableSet_Iic left,
    setIntegral_congr_fun measurableSet_Ioi right,integral_const_mul,integral_const_mul,
    integral_exp_mul_Iic ha,integral_exp_mul_Ioi (neg_lt_zero.mpr hb),neg_div_neg_eq,
    ← mul_div_assoc,← mul_div_assoc,← exp_add,← exp_add]
  have e₁ : B+a*(A-B) = a*A+b*B := by linarith only [congrArg (· * B) sum]
  have e₂ : A+ -b*(A-B) = a*A+b*B := by linarith only [congrArg (· * A) sum]
  rw [e₁,e₂]
  field_simp
  linarith only [sum]

/-- Remove the jump at zero before integration. -/
theorem jump {f : ℝ → ℝ} {m : ℝ}
    (hi : Integrable (fun r => f r-(Ioi (0:ℝ)).indicator (fun _ => m) r))
    {d : ℝ} (hd : 0 ≤ d) :
    Integrable (fun r => f (r+d)-f r) ∧ (∫ r, f (r+d)-f r) = d*m := by
  let g (r : ℝ) := f r-(Ioi (0:ℝ)).indicator (fun _ => m) r
  have e : (fun r => f (r+d)-f r) =
      fun r => g (r+d)-g r+(Ioc (-d) 0).indicator (fun _ => m) r := by
    funext r
    simp only [g,indicator,mem_Ioi,mem_Ioc]
    split_ifs <;> grind
  have step : Integrable ((Ioc (-d) 0).indicator (fun _ => m)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  change Integrable g at hi
  have dg : Integrable (fun r => g (r+d)-g r) := (hi.comp_add_right d).sub hi
  rw [e]
  refine ⟨dg.add step,?_⟩
  rw [integral_add dg step,integral_sub (hi.comp_add_right d) hi,integral_add_right_eq_self g d,
    sub_self,zero_add,integral_indicator_const _ measurableSet_Ioc,Real.volume_real_Ioc,zero_sub,
    neg_neg,max_eq_left hd,smul_eq_mul]

end HeightGeometry.Lines
