import ExactScale

/-!
# Half of the mass at a centered normal cut

A nondegenerate centered normal law has no atom at zero.
Each of the two half-lines has mass one half.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal

namespace HeightGeometry.Angles

theorem normal_half (q : ℝ≥0) (hq : q ≠ 0) :
    (gaussianReal 0 q).real (Ici 0) = 1/2 := by
  let P := gaussianReal 0 q
  have n : NullSingletonClass P := nullSingletonClass_gaussianReal hq
  have eq : P.map (fun x => -x) = P := by simp [P,gaussianReal_map_neg]
  have e : P.real (Ici 0) = P.real (Iic 0) := by
    have s : (fun x : ℝ => -x) ⁻¹' Ici 0 = Iic 0 := by ext; simp
    calc
      P.real (Ici 0) = (P.map (fun x => -x)).real (Ici 0) := by rw [eq]
      _ = P.real (Iic 0) := by
        rw [Measure.real_def,Measure.map_apply measurable_neg measurableSet_Ici,s,Measure.real_def]
  have c := measureReal_compl (μ := P) (measurableSet_Ici (a := (0:ℝ)))
  rw [compl_Ici,measureReal_congr Iio_ae_eq_Iic,probReal_univ] at c
  change P.real (Ici 0) = 1/2
  linarith only [e,c]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem half {X : Ω → ℝ} {q : ℝ≥0} (mx : Measurable X)
    (law : P.map X = gaussianReal 0 q) (hq : q ≠ 0) :
    P.real {ω | 0 ≤ X ω} = 1/2 := by
  have eq := normal_half q hq
  rw [← law,Measure.real_def,Measure.map_apply mx measurableSet_Ici] at eq
  exact eq

theorem avoid_zero {X : Ω → ℝ} {q : ℝ≥0} (mx : Measurable X)
    (law : P.map X = gaussianReal 0 q) (hq : q ≠ 0) :
    ∀ᵐ ω ∂P, X ω ≠ 0 := by
  have _ : NullSingletonClass (gaussianReal 0 q) := nullSingletonClass_gaussianReal hq
  have eq := measure_singleton (μ := gaussianReal 0 q) 0
  rw [← law,Measure.map_apply mx (measurableSet_singleton _)] at eq
  rw [ae_iff]
  simpa only [ne_eq,not_not] using! eq

end HeightGeometry.Angles
