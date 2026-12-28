import JoinHull
import JoinSupport

/-!
# Sums of segments

A support function has a fixed increment if an extension
by any nonnegative multiple changes all values by the
same scaled amount. This holds for finite sums of segments.
-/

noncomputable section
open MetricLattice ValuedLattice Set Filter Topology

namespace HeightGeometry.Joins
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {L : Type*} [Lattice L] [MetricLattice L] {u : E → L} {p : E →ₗ[ℝ] ℝ}

variable {T : Type} [TopologicalSpace T] {q : E →ₗ[ℝ] C(T,ℝ)}

/-- An extension that works at all scales and with every list. -/
def Increment (q : E →ₗ[ℝ] C(T,ℝ)) (u : E → L) (f : C(T,ℝ)) (c : ℝ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → ∀ (J : Type) [Fintype J] [Nonempty J] (A : J → E),
    ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (B : K → E),
      roof q B = roof q A+a • f ∧ val (supAll (u ∘ B)) = val (supAll (u ∘ A))+a*c

/-- Support order detects containment of joins. -/
def Detects (q : E →ₗ[ℝ] C(T,ℝ)) (u : E → L) : Prop :=
  ∀ (I J : Type) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] (A : I → E) (B : J → E),
    roof q A ≤ roof q B → supAll (u ∘ A) ≤ supAll (u ∘ B)

namespace Increment
variable {f g : C(T,ℝ)} {c d : ℝ}

theorem zero : Increment q u 0 0 := by
  intro a _ K fk nk A
  exact ⟨K,fk,nk,A,by simp,by simp⟩

theorem add (hf : Increment q u f c) (hg : Increment q u g d) :
    Increment q u (f+g) (c+d) := by
  intro a ha K fk nk A
  obtain ⟨S,fs,ns,B,b,e⟩ := hf a ha K A
  obtain ⟨U,fu,nu,C,w,r⟩ := hg a ha S B
  exact ⟨U,fu,nu,C,by rw [w,b,smul_add,add_assoc],by rw [r,e,mul_add,add_assoc]⟩

theorem scale (hf : Increment q u f c) {b : ℝ} (hb : 0 ≤ b) :
    Increment q u (b • f) (b*c) := by
  intro a ha K fk nk A
  obtain ⟨S,fs,ns,B,w,r⟩ := hf (a*b) (mul_nonneg ha hb) K A
  exact ⟨S,fs,ns,B,by rw [w,mul_smul],by rw [r,mul_assoc]⟩

theorem sum {X : Type} (s : Finset X) {F : X → C(T,ℝ)} {w : X → ℝ}
    (each : ∀ i, Increment q u (F i) (w i)) :
    Increment q u (∑ i ∈ s, F i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (each i).add ih

theorem segment (h : ConvexJoins u p) (x : E) :
    Increment q u (hinge q x) (val (u 0 ⊔ u x)) := by
  intro a ha K fk nk A
  exact ⟨K ⊕ K,inferInstance,inferInstance,Sum.elim A (fun i => A i+a • x),
    by rw [roof_segment,hinge_scale _ _ ha],by rw [h.add_segment,h.scale _ ha]⟩

theorem compare (det : Detects q u) (A : I → E) (B : J → E)
    (hf : Increment q u f c) (hg : Increment q u g d) {a : ℝ} (ha : 0 ≤ a)
    (le : roof q A+a • f ≤ roof q B+a • g) :
    val (supAll (u ∘ A))+a*c ≤ val (supAll (u ∘ B))+a*d := by
  obtain ⟨S,fs,ns,A',e,w⟩ := hf a ha I A
  obtain ⟨U,fu,nu,B',r,v⟩ := hg a ha J B
  rw [← e,← r] at le
  rw [← w,← v]
  exact val_mono (det S U A' B' le)

end Increment
end HeightGeometry.Joins
