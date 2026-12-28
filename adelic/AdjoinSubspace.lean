import ClosedEvents

/-!
# Adjoining one subspace to a distributive lattice

If intersection with a subspace preserves joins on the
lattice, the larger lattice is distributive. Its elements
have the form U ⊔ (X ⊓ V) with U ≤ V in the original lattice.
-/

noncomputable section
open ValuedLattice MetricLattice CompleteMetricLattice
namespace HeightGeometry.Frame
variable {L : Type*} [CompleteMetricLattice L] {D : Sublattice L} {X : L}
  (d : D.IsDistributive) (top : ⊤ ∈ D) (bot : ⊥ ∈ D)
  (law : ∀ U ∈ D, ∀ V ∈ D, X ⊓ (U ⊔ V) = (X ⊓ U) ⊔ (X ⊓ V))
local notation "p(" U "," V ")" => (U ⊔ X ⊓ V)

include law

theorem dual_join {U V : L} (u : U ∈ D) (v : V ∈ D) :
    (X ⊔ U) ⊓ (X ⊔ V) = X ⊔ (U ⊓ V) := by
  symm
  apply eq_of_le_of_val_le (le_inf (sup_le_sup_left inf_le_left _) (sup_le_sup_left inf_le_right _))
  have e := val_sup_add_val_inf (X ⊔ U) (X ⊔ V)
  rw [sup_sup_sup_comm,sup_idem] at e
  have b := val_sup_add_val_inf (X ⊓ U) (X ⊓ V)
  rw [← law U u V v,inf_inf_inf_comm,inf_idem] at b
  linarith only [e,b,val_sup_add_val_inf X U,val_sup_add_val_inf X V,
    val_sup_add_val_inf X (U ⊔ V),val_sup_add_val_inf X (U ⊓ V),val_sup_add_val_inf U V]

theorem pair_meet {U V R S : L} (u : U ∈ D) (r : R ∈ D) (l : U ≤ V) (k : R ≤ S) :
    p(U,V) ⊓ p(R,S) = p((U ⊓ R),(V ⊓ S)) := by
  have e {A B : L} (le : A ≤ B) : p(A,B) = (X ⊔ A) ⊓ B := by
    rw [sup_comm X A,← sup_inf_assoc_of_le _ le]
  rw [e l,e k,e (inf_le_inf l k),inf_inf_inf_comm,dual_join law u r]

theorem pair_join {U V R S : L} (v : V ∈ D) (s : S ∈ D) :
    p(U,V) ⊔ p(R,S) = p((U ⊔ R),(V ⊔ S)) := by
  rw [sup_sup_sup_comm,law V v S s]

include top bot d in
theorem adjoin_distributive :
    ∃ C : Sublattice L, D ≤ C ∧ X ∈ C ∧ C.IsDistributive := by
  let T := {Z : L | ∃ U ∈ D, ∃ V ∈ D, U ≤ V ∧ Z = p(U,V)}
  have a : ∀ U ∈ T, ∀ V ∈ T, U ⊔ V ∈ T := by
    rintro _ ⟨U,u,V,v,l,rfl⟩ _ ⟨R,r,S,s,k,rfl⟩
    exact ⟨_,D.sup_mem u r,_,D.sup_mem v s,sup_le_sup l k,pair_join law v s⟩
  have b : ∀ U ∈ T, ∀ V ∈ T, U ⊓ V ∈ T := by
    rintro _ ⟨U,u,V,v,l,rfl⟩ _ ⟨R,r,S,s,k,rfl⟩
    exact ⟨_,D.inf_mem u r,_,D.inf_mem v s,inf_le_inf l k,pair_meet law u r l k⟩
  refine ⟨⟨T,a,b⟩,fun U u => ⟨U,u,U,u,le_rfl,(sup_eq_left.mpr inf_le_right).symm⟩,
    ⟨⊥,bot,⊤,top,bot_le,by simp⟩,?_⟩
  rintro _ ⟨U,u,V,v,l,rfl⟩ _ ⟨R,r,S,s,k,rfl⟩ _ ⟨Y,y,Z,z,j,rfl⟩
  rw [pair_join law s z,pair_meet law u (D.sup_mem r y) l (sup_le_sup k j),
    pair_meet law u r l k,pair_meet law u y l j,
    pair_join law (D.inf_mem v s) (D.inf_mem v z),d U u R r Y y,d V v S s Z z]

end HeightGeometry.Frame
