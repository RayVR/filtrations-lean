import VisibleLimits

/-!
# Agreement of two laws on a common probability space

Agreement modulo null sets extends from generators to
the closed sublattice they generate.
-/

noncomputable section
open MeasureTheory MetricLattice ValuedLattice CompleteMetricLattice
  Filter Topology Set
open scoped ENNReal NNReal

namespace HeightGeometry.FlatLaw.Law
variable {L : Type*} [CompleteMetricLattice L] {D : Sublattice L}
  {Ω : Type*} [MeasurableSpace Ω] {E : L → Set Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] (h : Law D P E)
  (closed : IsClosed (D : Set L))
variable {H : L → Set Ω} (j : Law D P H)

include h j closed

theorem agreement :
    ∃ C : Sublattice L, IsClosed (C : Set L) ∧ ∀ U, U ∈ C ↔ U ∈ D ∧ E U =ᵐ[P] H U := by
  let W := {U | U ∈ D ∧ E U =ᵐ[P] H U}
  have a : ∀ U ∈ W, ∀ V ∈ W, U ⊔ V ∈ W := by
    rintro U ⟨u,e⟩ V ⟨v,f⟩
    refine ⟨D.sup_mem u v,?_⟩
    filter_upwards [h.sup u v,j.sup u v,e,f] with ω p q r s
    exact p.trans ((or_congr r s).trans q.symm)
  have b : ∀ U ∈ W, ∀ V ∈ W, U ⊓ V ∈ W := by
    rintro U ⟨u,e⟩ V ⟨v,f⟩
    refine ⟨D.inf_mem u v,?_⟩
    filter_upwards [h.inf u v,j.inf u v,e,f] with ω p q r s
    exact p.trans ((and_congr r s).trans q.symm)
  refine ⟨⟨W,a,b⟩,?_,fun _ => Iff.rfl⟩
  change IsClosed W
  apply isClosed_of_closure_subset
  intro U k
  have u : U ∈ D := closure_minimal (show W ⊆ D from fun _ w => w.1) closed k
  refine ⟨u,measure_symmDiff_eq_zero_iff.mp ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp ?_)⟩
  by_contra! ne
  have pos := lt_of_le_of_ne (measureReal_nonneg (μ := P) (s := symmDiff (E U) (H U))) ne.symm
  obtain ⟨V,⟨v,e⟩,t⟩ := Metric.mem_closure_iff.mp k _ (half_pos pos)
  have c := measureReal_symmDiff_le (μ := P) (s := E U) (t := E V) (H U)
  have f := measureReal_symmDiff_le (μ := P) (s := E V) (t := H V) (H U)
  rw [h.distance u v] at c
  rw [j.distance v u,dist_comm V U,
    ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr (measure_symmDiff_eq_zero_iff.mpr e))] at f
  linarith only [c,f,t]

end HeightGeometry.FlatLaw.Law
