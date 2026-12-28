import HingeProjection
import ExactScale

/-!
# Two normal coordinates

The law of a pair follows from its one-dimensional projections.
For two rotated unit coordinates only the angle difference
occurs in the variance.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal

namespace HeightGeometry.Angles

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def plane : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

instance : IsProbabilityMeasure plane := by unfold plane; infer_instance

theorem projection (a b : ℝ) :
    plane.map (fun p => a*p.1+b*p.2) =
    gaussianReal 0 ⟨a^2+b^2,by positivity⟩ := by
  let f (t : ℝ) := a*t
  let g (t : ℝ) := b*t
  have mf : Measurable f := measurable_const.mul measurable_id
  have mg : Measurable g := measurable_const.mul measurable_id
  have ind : IndepFun (f ∘ Prod.fst) (g ∘ Prod.snd) plane := indepFun_prod mf mg
  change plane.map (f ∘ Prod.fst + g ∘ Prod.snd) = _
  rw [ind.map_add_eq_map_conv_map (mf.comp measurable_fst) (mg.comp measurable_snd),
    ← Measure.map_map mf measurable_fst,← Measure.map_map mg measurable_snd]
  simp only [f,g,plane,Measure.map_fst_prod,Measure.map_snd_prod,measure_univ,one_smul,
    gaussianReal_map_const_mul,mul_zero,mul_one,gaussianReal_conv_gaussianReal,zero_add]
  rfl

def ray (s : ℝ) (z : ℝ × ℝ) : ℝ := cos s * z.1 + sin s * z.2

theorem meas_ray (s : ℝ) : Measurable (ray s) := by unfold ray; fun_prop

theorem proj_ray (s t a b : ℝ) (q : ℝ≥0)
    (eq : (q : ℝ) = a^2+b^2+2*a*b*cos (t-s)) :
    plane.map (fun p => a*ray s p+b*ray t p) = gaussianReal 0 q := by
  have h : (fun p => a*ray s p+b*ray t p) =
      fun p => (a*cos s+b*cos t)*p.1+(a*sin s+b*sin t)*p.2 := by
    funext p
    unfold ray
    ring
  rw [h,projection]
  congr 1
  apply NNReal.eq
  change (a*cos s+b*cos t)^2+(a*sin s+b*sin t)^2 = _
  rw [eq,cos_sub]
  linear_combination a^2 * (sin_sq_add_cos_sq s) + b^2 * (sin_sq_add_cos_sq t)

theorem pair {T : Type*} [MeasurableSpace T] {x y : T → ℝ}
      (l : Measurable x) (r : Measurable y) : Measurable (fun ω => ![x ω,y ω]) := by
    apply Measurable.of_eval
    intro i
    fin_cases i
    · exact l
    · exact r

theorem coords {X Y : Ω → ℝ} {X' Y' : Ω' → ℝ}
    (mx : Measurable X) (my : Measurable Y) (mx' : Measurable X') (my' : Measurable Y')
    (eq : ∀ a b : ℝ, P.map (fun ω => a*X ω+b*Y ω) = Q.map (fun ω => a*X' ω+b*Y' ω)) :
    P.map (fun ω => ![X ω,Y ω]) = Q.map (fun ω => ![X' ω,Y' ω]) := by
  apply Joins.joint_distribution (pair mx my) (pair mx' my')
  intro x
  simpa [dotProduct,Fin.sum_univ_two] using eq (x 0) (x 1)

theorem cross_equal {X Y : Ω → ℝ} {X' Y' : Ω' → ℝ}
    (mx : Measurable X) (my : Measurable Y) (mx' : Measurable X') (my' : Measurable Y')
    (eq : ∀ a b : ℝ, P.map (fun ω => a*X ω+b*Y ω) = Q.map (fun ω => a*X' ω+b*Y' ω)) :
    P.real {ω | 0 ≤ X ω ∧ Y ω < 0} = Q.real {ω | 0 ≤ X' ω ∧ Y' ω < 0} := by
  let S := {p : Fin 2 → ℝ | 0 ≤ p 0 ∧ p 1 < 0}
  have ms : MeasurableSet S := (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
    (measurableSet_lt (measurable_pi_apply 1) measurable_const)
  have h := congrArg (fun m : Measure (Fin 2 → ℝ) => m S) (coords mx my mx' my' eq)
  simp only [Measure.map_apply (pair mx my) ms,Measure.map_apply (pair mx' my') ms] at h
  exact congrArg ENNReal.toReal h

end HeightGeometry.Angles
