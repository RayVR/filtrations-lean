import SelectionLattice

/-!
# Finite covers certify a subspace equality

A lower bound may use a different member at every
argument. It suffices that the whole list be finite.
The upper bound uses meets and hence the common shift.
-/

noncomputable section
open MeasureTheory MetricLattice ValuedLattice Set HeightGeometry.Joins
namespace HeightGeometry.Columns
variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {L : Type*} [Lattice L] [MetricLattice L]
  {Ω I J : Type} [MeasurableSpace Ω] {r : Ω → E →ₗ[ℝ] ℝ}
  {P : Measure Ω} {u : E → L} {X : I → Ω → ℝ}
  (ir : ∀ x, Integrable (fun ω => r ω x) P)
  (values : Values u r P) (closed : ∀ f, Selection X f → Polyhedral r f)
variable [Nonempty Ω] [Finite J] {F : J → Ω → ℝ} {B : J → L}
  {f : Ω → ℝ} {A D : L}

include values in
theorem cover_below (h : Represents u r f A)
    (each : ∀ j, Represents u r (F j) (B j))
    (cover : ∀ ω, ∃ j, B j ≤ D ∧ f ω ≤ F j ω) : A ≤ D := by
  classical
  let s := {j | B j ≤ D}.toFinite
  obtain ⟨j,le,_⟩ := cover (Classical.arbitrary Ω)
  have ne : s.toFinset.Nonempty := ⟨j,s.mem_toFinset.mpr le⟩
  apply le_trans _ (Finset.sup'_le ne B (fun _ e => s.mem_toFinset.mp e))
  apply h.le values (sup_rep (F := F) ne (fun i _ => each i))
  intro a
  obtain ⟨i,hi,lo⟩ := cover a
  exact lo.trans (Finset.le_sup' (fun k => F k a) (s.mem_toFinset.mpr hi))

include ir values closed in
theorem cover_above (h : Represents u r f A)
    (sel : ∀ j, Selection X (F j)) (each : ∀ j, Represents u r (F j) (B j))
    (cover : ∀ ω, ∃ j, D ≤ B j ∧ F j ω ≤ f ω) : D ≤ A := by
  classical
  let s := {j | D ≤ B j}.toFinite
  obtain ⟨j,le,_⟩ := cover (Classical.arbitrary Ω)
  have ne : s.toFinset.Nonempty := ⟨j,s.mem_toFinset.mpr le⟩
  apply le_trans (Finset.le_inf' ne B (fun _ e => s.mem_toFinset.mp e))
  apply (inf_rep ir values closed (F := F) ne (fun i _ => sel i) (B := B)
    (fun i _ => each i)).le values h
  intro a
  obtain ⟨i,hi,lo⟩ := cover a
  exact (Finset.inf'_le (fun k => F k a) (s.mem_toFinset.mpr hi)).trans lo

end HeightGeometry.Columns
