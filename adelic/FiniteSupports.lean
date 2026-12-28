import LinearJoins

/-!
# Finite maxima of linear forms

Two operations preserve this class. Take the maximum by
a disjoint union, or take the sum by a Cartesian product.
Keep the lattice representative when it is needed.
-/

noncomputable section
open MeasureTheory MetricLattice ValuedLattice Set

namespace HeightGeometry.Joins
variable {E : Type} [AddCommGroup E] [Module ℝ E] {L : Type*} [Lattice L] [MetricLattice L]
  {Ω : Type*} {r : Ω → E →ₗ[ℝ] ℝ} {u : E → L} {f g : Ω → ℝ} {B C : L}

/-- The support of a polytope, restricted to the tests r. -/
def Polyhedral (r : Ω → E →ₗ[ℝ] ℝ) (f : Ω → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (A : I → E),
    ∀ ω, f ω = supAll fun i => r ω (A i)

/-- One list realizes the lattice element and the support. -/
def Represents (u : E → L) (r : Ω → E →ₗ[ℝ] ℝ) (f : Ω → ℝ) (B : L) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (A : I → E),
    B = supAll (u ∘ A) ∧ ∀ ω, f ω = supAll fun i => r ω (A i)

omit [MetricLattice L] in
theorem Represents.single (x : E) :
    Represents u r (fun ω => r ω x) (u x) :=
  ⟨Unit,inferInstance,inferInstance,fun _ => x,(supAll_const _).symm,
    fun _ => (supAll_const _).symm⟩

theorem Polyhedral.single (x : E) :
    Polyhedral r (fun ω => r ω x) :=
  ⟨Unit,inferInstance,inferInstance,fun _ => x,fun _ => (supAll_const _).symm⟩

omit [MetricLattice L] in
theorem Polyhedral.exists_rep (h : Polyhedral r f) (u : E → L) : ∃ B, Represents u r f B := by
  obtain ⟨I,k,n,A,eq⟩ := h
  exact ⟨_,I,k,n,A,rfl,eq⟩

omit [MetricLattice L] in
theorem Represents.polyhedral (h : Represents u r f B) : Polyhedral r f := by
  obtain ⟨I,k,n,A,_,eq⟩ := h
  exact ⟨I,k,n,A,eq⟩

omit [MetricLattice L] in
theorem Represents.max (h : Represents u r f B) (k : Represents u r g C) :
    Represents u r (fun ω => max (f ω) (g ω)) (B ⊔ C) := by
  obtain ⟨I,m,n,A,rfl,h⟩ := h
  obtain ⟨J,s,t,D,rfl,k⟩ := k
  refine ⟨I ⊕ J,inferInstance,inferInstance,Sum.elim A D,(combine ..).symm,fun ω => ?_⟩
  simp only [h,k]
  exact (combine (r ω) A D).symm

theorem Polyhedral.max (h : Polyhedral r f) (k : Polyhedral r g) :
    Polyhedral r (fun ω => max (f ω) (g ω)) := by
  obtain ⟨_,x⟩ := h.exists_rep (fun _ => false)
  obtain ⟨_,y⟩ := k.exists_rep (fun _ => false)
  exact (x.max y).polyhedral

theorem Polyhedral.add (h : Polyhedral r f) (k : Polyhedral r g) :
    Polyhedral r (fun ω => f ω+g ω) := by
  obtain ⟨I,m,n,A,h⟩ := h
  obtain ⟨J,s,t,D,k⟩ := k
  refine ⟨I × J,inferInstance,inferInstance,fun p => A p.1+D p.2,fun ω => ?_⟩
  simp only [h,k,map_add]
  apply le_antisymm
  · obtain ⟨i,e⟩ := attains fun i => r ω (A i)
    obtain ⟨j,d⟩ := attains fun j => r ω (D j)
    rw [e,d]
    exact member (fun p : I × J => r ω (A p.1)+r ω (D p.2)) (i,j)
  exact upper fun p => add_le_add (member (fun i => r ω (A i)) p.1)
    (member (fun j => r ω (D j)) p.2)

theorem Polyhedral.zero : Polyhedral r (fun _ => 0) := by
  simpa only [map_zero] using single (r := r) 0

theorem Polyhedral.sum {I : Type} (S : Finset I) {F : I → Ω → ℝ}
    (each : ∀ i ∈ S, Polyhedral r (F i)) :
    Polyhedral r (fun ω => ∑ i ∈ S, F i ω) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (each i (by simp)).add (ih fun j hj => each j (by simp [hj]))

theorem Polyhedral.sup {I : Type} (S : Finset I) (hs : S.Nonempty) {F : I → Ω → ℝ}
    (each : ∀ i ∈ S, Polyhedral r (F i)) :
    Polyhedral r (fun ω => S.sup' hs fun i => F i ω) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simp only [Finset.sup'_singleton]
    exact each i (by simp)
  | cons i s hi ne ih =>
    simp only [Finset.sup'_cons ne]
    exact (each i (by simp)).max (ih fun j hj => each j (by simp [hj]))

end HeightGeometry.Joins
