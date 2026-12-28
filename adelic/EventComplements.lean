import EventIndicators

/-!
# Complementary events inside a distributive sublattice

Almost sure equality identifies subspaces uniquely in the lattice.
A pair of complementary events gives a direct sum.
-/

noncomputable section
open MeasureTheory MetricLattice ValuedLattice CompleteMetricLattice
  Filter Topology Set
open scoped ENNReal NNReal

namespace HeightGeometry.FlatLaw.Law
variable {L : Type*} [CompleteMetricLattice L] {D : Sublattice L}
  {Ω : Type*} [MeasurableSpace Ω] {E : L → Set Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] (h : Law D P E)
  (closed : IsClosed (D : Set L)) (top : ⊤ ∈ D) (bot : ⊥ ∈ D)
  (one : val (⊤ : L) = 1)
  {X Y : L} {S : Set Ω}
include h

theorem faithful (x : X ∈ D) (y : Y ∈ D) (eq : E X =ᵐ[P] E Y) : X = Y := by
  have e := h.inf x y
  have a : E (X ⊓ Y) =ᵐ[P] E X := by
    filter_upwards [eq,e] with ω r s
    exact s.trans (and_iff_left_of_imp r.mp)
  have f (U : L) (u : U ∈ D) (l : X ⊓ Y ≤ U) (r : E (X ⊓ Y) =ᵐ[P] E U) :
      X ⊓ Y = U :=
    eq_of_le_of_val_le l (by rw [← h.mass (D.inf_mem x y),← h.mass u,measureReal_congr r])
  exact (f X x inf_le_left a).symm.trans (f Y y inf_le_right (a.trans eq))

include top bot one in
theorem complement_iff (x : X ∈ D) (y : Y ∈ D) :
    E Y =ᵐ[P] (E X)ᶜ ↔ X ⊓ Y = ⊥ ∧ X ⊔ Y = ⊤ := by
  constructor
  · intro eq
    constructor
    · apply h.faithful (D.inf_mem x y) bot
      filter_upwards [h.inf x y,eq,h.void bot rfl] with ω a b e
      exact a.trans (iff_of_false (fun u => b.mp u.2 u.1) e)
    apply h.faithful (D.sup_mem x y) top
    filter_upwards [h.sup x y,eq,h.full top one] with ω a b e
    exact a.trans (iff_of_true ((em (ω ∈ E X)).imp_right b.mpr) (e.mpr trivial))
  rintro ⟨d,j⟩
  have g := h.sup x y
  rw [j] at g
  filter_upwards [h.inf x y,g,h.full top one,h.void (D.inf_mem x y) d] with ω a b e z
  exact ⟨fun y' x' => z (a.mpr ⟨x',y'⟩),fun n => (b.mp (e.mpr trivial)).resolve_left n⟩

include bot in
theorem finite_union {ι : Type*} (f : ι → L) (s : Finset ι)
    (ok : ∀ i, f i ∈ D) :
    E (s.sup f) =ᵐ[P] ⋃ i ∈ s, E (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    simp only [Finset.notMem_empty,iUnion_of_empty,iUnion_empty]
    filter_upwards [h.void bot rfl] with ω e
    exact iff_of_false e id
  | @insert i s hi ih =>
    have fs : s.sup f ∈ D :=
      Finset.sup_mem (D : Set L) bot (fun _ ha _ hb => D.sup_mem ha hb) s f (fun j _ => ok j)
    rw [Finset.sup_insert,Finset.set_biUnion_insert]
    filter_upwards [h.sup (ok i) fs,ih] with ω eq eq'
    exact eq.trans (or_congr (Iff.rfl) eq')

end HeightGeometry.FlatLaw.Law
