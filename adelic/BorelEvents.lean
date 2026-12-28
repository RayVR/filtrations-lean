import EventUnions

/-!
# Borel functions of countably many coordinates

The events with both parts in a closed sublattice form a
sigma algebra modulo null sets. Thus measurable statistics
of site values give actual complementary subspaces.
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
include closed top bot one

theorem borel {ι : Type*} (f : ι → Ω → ℝ)
    (ok : ∀ i t, ∃ X Y : L, X ∈ D ∧ Y ∈ D ∧
      E X =ᵐ[P] {ω | t ≤ f i ω} ∧ E Y =ᵐ[P] {ω | t ≤ f i ω}ᶜ)
    {B : Set (ι → ℝ)} (meas : MeasurableSet B) :
    ∃ X Y : L, X ∈ D ∧ Y ∈ D ∧ E X =ᵐ[P] {ω | (fun i => f i ω) ∈ B} ∧
      E Y =ᵐ[P] {ω | (fun i => f i ω) ∈ B}ᶜ := by
  let good (S : Set Ω) : Prop :=
    ∃ X Y : L, X ∈ D ∧ Y ∈ D ∧ E X =ᵐ[P] S ∧ E Y =ᵐ[P] Sᶜ
  have empty : good ∅ := by
    refine ⟨⊥,⊤,bot,top,?_,by simpa using h.full top one⟩
    filter_upwards [h.void bot rfl] with ω e
    exact iff_of_false e id
  have compl (S) (g : good S) : good Sᶜ := by
    obtain ⟨x,y,p,q,u,v⟩ := g
    exact ⟨y,x,q,p,v,by simpa using u⟩
  have union (s : ℕ → Set Ω) (g : ∀ i, good (s i)) : good (⋃ i, s i) := by
    choose x y p q u v using g
    have eq (i) : E (y i) =ᵐ[P] (E (x i))ᶜ := by
      filter_upwards [u i,v i] with ω a b
      exact b.trans (not_congr a.symm)
    obtain ⟨X,Y,w,z,e,k⟩ := h.countable_union closed top bot one x y p q eq
    have r : (⋃ i, E (x i)) =ᵐ[P] ⋃ i, s i := by
      filter_upwards [ae_all_iff.mpr u] with ω a
      simp only [mem_iUnion]
      exact exists_congr a
    exact ⟨X,Y,w,z,e.trans r,k.trans (r.mono fun _ a => not_congr a)⟩
  let m : MeasurableSpace Ω := ⟨good,empty,compl,union⟩
  have hmeas : Measurable[m] (fun ω i => f i ω) :=
    Measurable.of_eval fun i => measurable_of_Ici fun t => ok i t
  exact hmeas meas

end HeightGeometry.FlatLaw.Law
