import FlatSquare
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# A rank law determines the squared norm

Read one filtration on any distributive sublattice that
contains its steps. A closed half-line law determines the
distribution. The second moment is independent of the
choice of sublattice.
-/

noncomputable section
open MeasureTheory ProbabilityTheory MetricLattice CompleteMetricLattice
  RealFiltration Set CatZeroCone
open scoped NNReal ENNReal

namespace HeightGeometry.FlatLaw
universe u
variable {L : Type u} [CompleteMetricLattice L]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Sublattice L} {E : L → Set Ω} {x : RealFiltration L}
  (h : Law D P E) (hx : x.StepsIn D) (one : val (⊤ : L) = 1)

include h hx one in
theorem Law.identified {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (tail : ∀ a : ℝ, val (x.step a) = ν.real (Ici a)) :
    IdentDistrib (read E x) id P ν := by
  refine ⟨(h.measurable _).aemeasurable,measurable_id.aemeasurable,?_⟩
  rw [Measure.map_id]
  apply Measure.ext_of_Ici
  intro a
  rw [Measure.map_apply (h.measurable _) measurableSet_Ici]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (measure_ne_top ν _)).mp
  exact (h.tail_mass hx one a).trans (tail a)

include one in
theorem normal_norm {q : ℝ≥0}
    (tail : ∀ a : ℝ, val (x.step a) = (gaussianReal 0 q).real (Ici a)) :
    ‖x‖^2 = (q:ℝ) := by
  have sp : Splits x 0 0 := by simp [Splits]
  obtain ⟨_,flat,xm,zm,_⟩ := sp.exists_isFlat
  obtain ⟨D,law,_,inside⟩ := flat.exists_isDistributive
  have zero := inside _ zm
  have top : ⊤ ∈ D := by simpa only [step_zero,le_refl,ite_true] using! zero 0
  have bot : ⊥ ∈ D := by simpa [step_zero,not_le.mpr (show (0:ℝ) < 1 from one_pos)] using! zero 1
  obtain ⟨Ω,m,P,E,h⟩ := representation law top bot one
  have eq := h.identified (inside x xm) one tail
  have var := variance_fun_id_gaussianReal (μ := 0) (v := q)
  rw [variance_eq_integral (X := fun z => z) (by fun_prop),integral_id_gaussianReal] at var
  simp only [sub_zero] at var
  rw [← h.square (inside x xm) one top bot,eq.sq.integral_eq]
  exact var

end HeightGeometry.FlatLaw
