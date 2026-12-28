import New.Foundations.Filtration.Events
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Finite laws in a flat

Within one distributive sublattice, the dimension of an
intersection acts as its probability. Splitting a cell
(V,J) at a step A gives the two cells (V ∧ A,J) and
(V,J ∨ A). Distributivity makes their masses add.
-/

noncomputable section
open MeasureTheory ProbabilityTheory MetricLattice CompleteMetricLattice RealFiltration
  Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace HeightGeometry.FlatLaw

variable {L : Type*} [CompleteMetricLattice L] {D : Sublattice L}
  {Ω : Type*} [MeasurableSpace Ω] {E : L → Set Ω}
  {V J A B : L}

theorem divide (law : D.IsDistributive) (v : V ∈ D) (j : J ∈ D) (a : A ∈ D) :
    relVal V J = relVal (V ⊓ A) J + relVal V (J ⊔ A) := by
  rw [relVal,relVal,relVal,law V v J j A a,inf_assoc,inf_comm A J,← inf_assoc]
  have mod := val_sup_add_val_inf (V ⊓ J) (V ⊓ A)
  rw [← inf_assoc,inf_eq_left.mpr (inf_le_left : V ⊓ J ≤ V)] at mod
  linarith only [mod]

/-- An event holds or fails on the cell. -/
def Decided (V J A : L) : Prop := V ≤ A ∨ A ≤ J

theorem finite_law (law : D.IsDistributive)
    (full : ∀ V, ∃ ω, ∀ A, ω ∈ E A ↔ V ≤ A)
    (meas : ∀ A, MeasurableSet (E A))
    {s : Set L} (fin : s.Finite) (sub : s ⊆ D)
    (v : V ∈ D) (j : J ∈ D) :
    ∃ μ : Measure Ω, μ univ = ENNReal.ofReal (relVal V J) ∧
    ∀ A ∈ D, A ∈ s ∨ Decided V J A →
    ∀ B ∈ D, B ∈ s ∨ Decided V J B →
      μ (E A ∩ E B) = ENNReal.ofReal (relVal (V ⊓ (A ⊓ B)) J) := by
  induction s, fin using Set.Finite.induction_on generalizing V J with
  | empty =>
    obtain ⟨ω,hω⟩ := full V
    refine ⟨ENNReal.ofReal (relVal V J) • Measure.dirac ω,by simp,?_⟩
    intro A _ ha B _ hb
    rw [smul_apply,Measure.dirac_apply' ω ((meas A).inter (meas B))]
    simp only [mem_empty_iff_false,false_or,Decided] at ha hb
    by_cases c : V ≤ A ∧ V ≤ B
    · rw [indicator_of_mem (show ω ∈ E A ∩ E B from ⟨(hω A).mpr c.1,(hω B).mpr c.2⟩),
        inf_eq_left.mpr (le_inf c.1 c.2)]
      simp
    have ge : A ⊓ B ≤ J := by
      by_cases u : V ≤ A
      · exact inf_le_right.trans (hb.resolve_left (fun h => c ⟨u,h⟩))
      exact inf_le_left.trans (ha.resolve_left u)
    have no : ω ∉ E A ∩ E B := by simpa [hω] using c
    rw [indicator_of_notMem no,relVal_of_le (inf_le_right.trans ge)]
    simp
  | @insert X s _ _ ih =>
    obtain ⟨x,inside⟩ := Set.insert_subset_iff.mp sub
    obtain ⟨μ,a,ma⟩ := ih inside (D.inf_mem v x) j
    obtain ⟨ν,b,mb⟩ := ih inside v (D.sup_mem j x)
    have parts (Y) (hy : Y ∈ insert X s ∨ Decided V J Y) :
        (Y ∈ s ∨ Decided (V ⊓ X) J Y) ∧ (Y ∈ s ∨ Decided V (J ⊔ X) Y) := by
      rcases hy with (rfl|h)|(h|h)
      · exact ⟨.inr (.inl inf_le_right),.inr (.inr le_sup_right)⟩
      · exact ⟨.inl h,.inl h⟩
      · exact ⟨.inr (.inl (inf_le_left.trans h)),.inr (.inl h)⟩
      exact ⟨.inr (.inr h),.inr (.inr (h.trans le_sup_left))⟩
    refine ⟨μ + ν,by rw [add_apply,a,b,divide law v j x,
      ENNReal.ofReal_add (relVal_nonneg ..) (relVal_nonneg ..)],?_⟩
    intro A da ha B db hb
    rw [add_apply,ma A da (parts _ ha).1 B db (parts _ hb).1,
      mb A da (parts _ ha).2 B db (parts _ hb).2,inf_right_comm V X,
      divide law (D.inf_mem v (D.inf_mem da db)) j x,
      ENNReal.ofReal_add (relVal_nonneg ..) (relVal_nonneg ..)]

end HeightGeometry.FlatLaw
