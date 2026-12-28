import PairVolume

/-!
# Cost of the positive part of a centred Gaussian
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HeightGeometry.Lines

theorem first_integral {q : ℝ} (hq : 0 < q) :
    (∫ z in Ioi (0:ℝ), z * exp (-(2*q)⁻¹ * z^2)) = q := by
  have e := integral_rpow_mul_exp_neg_mul_rpow
    (by norm_num : (0:ℝ) < 2) (by norm_num : (-1:ℝ) < 1)
    (by positivity : 0 < (2*q)⁻¹)
  rw [show (-(1+1)/2:ℝ) = -1 by norm_num,show ((1+1)/2:ℝ) = 1 by norm_num,
    Real.Gamma_one,Real.rpow_neg_one,inv_inv] at e
  norm_cast at e
  simp only [pow_one] at e
  linarith only [e]

theorem normal_hinge (q : ℝ≥0) :
    normalMax q 0 0 = √((q:ℝ)/(2*π)) := by
  by_cases z : q = 0
  · simp [z,normalMax,gaussianReal_zero_var]
  have pos : 0 < (q:ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero z)
  unfold normalMax
  rw [integral_gaussianReal_eq_integral_smul z]
  have f : (fun x : ℝ => gaussianPDFReal 0 q x • max (0+x) 0) =
      (Ioi (0:ℝ)).indicator (fun x => (√(2*π*q))⁻¹ * (x * exp (-(2*(q:ℝ))⁻¹ * x^2))) := by
    funext x
    rw [smul_eq_mul,zero_add]
    rcases lt_or_ge 0 x with p|n
    · rw [indicator_of_mem p,max_eq_left p.le,gaussianPDFReal,sub_zero]
      rw [div_eq_mul_inv]
      ring_nf
    rw [indicator_of_notMem n.not_gt,max_eq_right n,mul_zero]
  rw [f,integral_indicator measurableSet_Ioi,integral_const_mul,first_integral pos]
  have h : 0 < 2*π*q := by positivity
  rw [← sq_eq_sq₀ (by positivity) (by positivity),Real.sq_sqrt (by positivity),
    mul_pow,inv_pow,Real.sq_sqrt h.le]
  field_simp

end HeightGeometry.Lines
