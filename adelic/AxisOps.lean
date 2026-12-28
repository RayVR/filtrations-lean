import ThreeAxes

/-!
# Ring operations as lattice terms

Intersect two graph conditions with a shared coordinate.
Adding a coordinate axis then forgets its old value.
For subtraction translate the second and third coordinates
by the same element and set the third to zero. The terms
work in every commutative ring.
-/

noncomputable section
open Set Function

namespace HeightGeometry.Coordinates
variable {R : Type} [CommRing R]
local notation "Sub" R:max => AddSubgroup (R × R × R)

theorem line_zero : line (0:R) = X R ⊔ Z R := by
  ext ⟨s,t,u⟩
  simp [mem_add_Z,mem_X,mem_line]

theorem line_one : line (1:R) = D R ⊔ Z R := by
  ext ⟨s,t,u⟩
  simp [mem_add_Z,mem_D,mem_line]

theorem diagonal (s t u : R) : (s,t,u) ∈ D R ⊔ X R ↔ t = u := by
  rw [mem_add_X]
  simp [mem_D,eq_comm]

theorem first_two (s t u : R) : (s,t,u) ∈ X R ⊔ Y R ↔ u = 0 := by
  simp [mem_add_Y,mem_X]

theorem last_two (s t u : R) : (s,t,u) ∈ Y R ⊔ Z R ↔ s = 0 := by
  simp [mem_add_Z,mem_Y]

def toThird (L : Sub R) := (L ⊓ (D R ⊔ X R)) ⊔ Y R

def fromThird (L : Sub R) := (L ⊓ (D R ⊔ X R)) ⊔ Z R

def toLastTwo (L : Sub R) := (toThird L ⊓ (D R ⊔ Z R)) ⊔ X R

theorem third (s t u a : R) : (s,t,u) ∈ toThird (line a) ↔ u = a*s := by
  simp [toThird,mem_add_Y,AddSubgroup.mem_inf,diagonal,mem_line,eq_comm]

theorem last (s t u a : R) : (s,t,u) ∈ toLastTwo (line a) ↔ u = a*t := by
  simp [toLastTwo,mem_add_X,AddSubgroup.mem_inf,third,← line_one,mem_line]

def product (L M : Sub R) := fromThird ((M ⊓ toLastTwo L) ⊔ Y R)

theorem line_mul (a b : R) : line (a*b) = product (line a) (line b) := by
  ext ⟨s,t,u⟩
  simp [mem_line,product,fromThird,mem_add_Z,mem_add_Y,
    AddSubgroup.mem_inf,last,diagonal,mul_assoc]

def difference (L M : Sub R) :=
  (((L ⊓ toThird M) ⊔ ((D R ⊔ X R) ⊓ (Y R ⊔ Z R))) ⊓ (X R ⊔ Y R)) ⊔ Z R

theorem line_sub (a b : R) : line (a-b) = difference (line a) (line b) := by
  ext ⟨s,t,u⟩
  rw [mem_line,difference,mem_add_Z]
  simp only [AddSubgroup.mem_inf,first_two,exists_eq_right]
  rw [AddSubgroup.mem_sup]
  constructor
  · intro e
    refine ⟨(s,a*s,b*s),⟨rfl,(third ..).mpr rfl⟩,(0,-(b*s),-(b*s)),
      ⟨(diagonal ..).mpr rfl,(last_two ..).mpr rfl⟩,?_⟩
    simp [e,add_mul,sub_eq_add_neg]
  rintro ⟨⟨x,y,z⟩,⟨p,q⟩,⟨i,j,k⟩,⟨l,r⟩,eq⟩
  change y = a*x at p
  have q := (third x y z b).mp q
  have l := (diagonal i j k).mp l
  have r := (last_two i j k).mp r
  simp only [Prod.mk_add_mk,Prod.mk.injEq,r,add_zero,p,q,l] at eq
  rw [← eq.2.1,← eq.1,sub_mul,eq_neg_of_add_eq_zero_right eq.2.2,sub_eq_add_neg]

end HeightGeometry.Coordinates
