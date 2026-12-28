import Mathlib

/-!
# Coordinates on a lattice of additive subgroups

The three axes and the diagonal form a projective frame.
The ring may have zero divisors. In three copies of its
additive group, joins and meets with the frame allow a
change of the two coordinates used for a graph.
-/

noncomputable section
open Set Function

namespace HeightGeometry.Coordinates
variable {R : Type} [CommRing R]
local notation "Sub" R:max => AddSubgroup (R × R × R)

def X (R : Type) [CommRing R] : Sub R := AddSubgroup.prod ⊤ ⊥

def Y (R : Type) [CommRing R] : Sub R :=
  AddSubgroup.prod ⊥ (AddSubgroup.prod ⊤ ⊥)

def Z (R : Type) [CommRing R] : Sub R :=
  AddSubgroup.prod ⊥ (AddSubgroup.prod ⊥ ⊤)

def D (R : Type) [CommRing R] : Sub R where
  carrier := {v | v.2.1 = v.1 ∧ v.2.2 = v.1}
  zero_mem' := ⟨rfl,rfl⟩
  add_mem' := fun a b => ⟨congrArg₂ (·+·) a.1 b.1,congrArg₂ (·+·) a.2 b.2⟩
  neg_mem' := fun a => ⟨congrArg Neg.neg a.1,congrArg Neg.neg a.2⟩

/-- The equation on the first and second coordinates. -/
def line (a : R) : Sub R where
  carrier := {v | v.2.1 = a*v.1}
  zero_mem' := (mul_zero _).symm
  add_mem' := fun x y => (congrArg₂ (·+·) x y).trans (mul_add ..).symm
  neg_mem' := fun x => (congrArg Neg.neg x).trans (mul_neg ..).symm

theorem mem_X (s t u : R) : (s,t,u) ∈ X R ↔ t = 0 ∧ u = 0 := by simp [X,AddSubgroup.mem_prod]

theorem mem_Y (s t u : R) : (s,t,u) ∈ Y R ↔ s = 0 ∧ u = 0 := by simp [Y,AddSubgroup.mem_prod]

theorem mem_Z (s t u : R) : (s,t,u) ∈ Z R ↔ s = 0 ∧ t = 0 := by simp [Z,AddSubgroup.mem_prod]

theorem mem_D (s t u : R) : (s,t,u) ∈ D R ↔ t = s ∧ u = s := Iff.rfl

theorem mem_line (s t u a : R) : (s,t,u) ∈ line a ↔ t = a*s := Iff.rfl

theorem mem_add_X (G : Sub R) (s t u : R) : (s,t,u) ∈ G ⊔ X R ↔ ∃ r, (r,t,u) ∈ G := by
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨⟨i,j,k⟩,m,⟨x,y,z⟩,e,q⟩
    obtain ⟨rfl,rfl⟩ := (mem_X ..).mp e
    simp only [Prod.mk_add_mk,add_zero,Prod.mk.injEq] at q
    exact ⟨i,by rwa [← q.2.1,← q.2.2]⟩
  rintro ⟨r,m⟩
  exact ⟨_,m,(s-r,0,0),by simp [mem_X],by simp⟩

theorem mem_add_Y (G : Sub R) (s t u : R) : (s,t,u) ∈ G ⊔ Y R ↔ ∃ r, (s,r,u) ∈ G := by
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨⟨i,j,k⟩,m,⟨x,y,z⟩,e,q⟩
    obtain ⟨rfl,rfl⟩ := (mem_Y ..).mp e
    simp only [Prod.mk_add_mk,add_zero,Prod.mk.injEq] at q
    exact ⟨j,by rwa [← q.1,← q.2.2]⟩
  rintro ⟨r,m⟩
  exact ⟨_,m,(0,t-r,0),by simp [mem_Y],by simp⟩

theorem mem_add_Z (G : Sub R) (s t u : R) : (s,t,u) ∈ G ⊔ Z R ↔ ∃ r, (s,t,r) ∈ G := by
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨⟨i,j,k⟩,m,⟨x,y,z⟩,e,q⟩
    obtain ⟨rfl,rfl⟩ := (mem_Z ..).mp e
    simp only [Prod.mk_add_mk,add_zero,Prod.mk.injEq] at q
    exact ⟨k,by rwa [← q.1,← q.2.1]⟩
  rintro ⟨r,m⟩
  exact ⟨_,m,(0,0,u-r),by simp [mem_Z],by simp⟩

end HeightGeometry.Coordinates
