import FlatMeasure

/-!
# Events represent lattice operations in a flat

Each identity holds outside a null set. The null set
can depend on the elements in that identity.
-/

noncomputable section
open MeasureTheory ProbabilityTheory MetricLattice CompleteMetricLattice RealFiltration
  Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

universe u
namespace HeightGeometry.FlatLaw

variable {L : Type u} [CompleteMetricLattice L] {D : Sublattice L}
  {Ω : Type*} [MeasurableSpace Ω] {E : L → Set Ω}
  {V J A B : L}
variable {P : Measure Ω} [IsProbabilityMeasure P] {x y : RealFiltration L}
  {a b : ℝ}

theorem event_eq {S T : Set Ω} (sub : S ≤ᵐ[P] T) (eq : P.real S = P.real T)
    (meas : MeasurableSet S) : S =ᵐ[P] T :=
  ae_eq_of_ae_subset_of_measure_ge sub
    ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top P S) (measure_ne_top P T)).mp eq).ge
    meas.nullMeasurableSet (measure_ne_top P T)

namespace Law

omit [IsProbabilityMeasure P] in
theorem mass (h : Law D P E) (ha : A ∈ D) : P.real (E A) = val A := by
  simpa only [inter_self,inf_idem] using h.2 _ ha _ ha

theorem mono (h : Law D P E) (ha : A ∈ D) (hb : B ∈ D) (le : A ≤ B) :
    E A ≤ᵐ[P] E B := by
  rw [ae_subset,← measureReal_eq_zero_iff]
  have eq := measureReal_inter_add_sdiff (μ := P) (s := E A) (h.1 B)
  rw [h.2 _ ha _ hb,inf_eq_left.mpr le,h.mass ha] at eq
  linarith

theorem inf (h : Law D P E) (ha : A ∈ D) (hb : B ∈ D) :
    E (A ⊓ B) =ᵐ[P] E A ∩ E B := by
  have hab := D.inf_mem ha hb
  refine event_eq ?_ ((h.mass hab).trans (h.2 _ ha _ hb).symm) (h.1 _)
  filter_upwards [h.mono hab ha inf_le_left,h.mono hab hb inf_le_right] with ω l r
  exact fun w => ⟨l w,r w⟩

theorem sup (h : Law D P E) (ha : A ∈ D) (hb : B ∈ D) :
    E (A ⊔ B) =ᵐ[P] E A ∪ E B := by
  have hab := D.sup_mem ha hb
  symm
  refine event_eq ?_ ?_ ((h.1 _).union (h.1 _))
  · filter_upwards [h.mono ha hab le_sup_left,h.mono hb hab le_sup_right] with ω l r
    exact fun w => Or.elim w l r
  have eq := measureReal_union_add_inter (μ := P) (s := E A) (h.1 B)
  rw [h.2 _ ha _ hb,h.mass ha,h.mass hb] at eq
  rw [h.mass hab]
  linarith only [eq,val_sup_add_val_inf A B]

theorem finite (h : Law D P E) (top : ⊤ ∈ D) (one : val (⊤ : L) = 1)
    {ι : Type*} (f : ι → L) (s : Finset ι) (ok : ∀ i ∈ s, f i ∈ D) :
    E (s.inf f) =ᵐ[P] ⋂ i ∈ s, E (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty]
    simp only [Finset.notMem_empty,iInter_of_empty,iInter_univ]
    exact event_eq (.of_forall fun _ _ => trivial) (by rw [h.mass top,one,probReal_univ]) (h.1 _)
  | @insert i s hi ih =>
    have a := ok i (Finset.mem_insert_self ..)
    have b := fun j hj => ok j (Finset.mem_insert_of_mem hj)
    have fs : s.inf f ∈ D := Finset.inf_mem (D : Set L) top (fun _ ha _ hb => D.inf_mem ha hb) s f b
    rw [Finset.inf_insert,Finset.set_biInter_insert]
    filter_upwards [h.inf a fs,ih b] with ω eq eq'
    exact eq.trans (and_congr_right fun _ => eq')

end Law
end HeightGeometry.FlatLaw
