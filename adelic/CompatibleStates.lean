import StateSpace

/-!
# Rank of a matrix of compatible states

The rows and columns are partial configurations. The
entry is one if their outputs agree. An identity
submatrix selects one representative per common output.
-/

noncomputable section
open Matrix Set
namespace HeightGeometry.Tower

variable (K : Type) [Field K] {X Y W : Type} [Fintype Y] (f : X → W) (g : Y → W)

open Classical in
def compatible : Matrix X Y K := Matrix.of fun x y => if f x = g y then 1 else 0

theorem compatibility_rank :
    (compatible K f g).rank = Nat.card ↥(range f ∩ range g) := by
  classical
  let T := ↥(range f ∩ range g)
  let : Finite T := Set.Finite.to_subtype ((Set.finite_range g).subset inter_subset_right)
  let := Fintype.ofFinite T
  rw [Nat.card_eq_fintype_card]
  have left (t : T) : ∃ x, f x = t.val := t.property.1
  have right (t : T) : ∃ y, g y = t.val := t.property.2
  choose l hl using left
  choose r hr using right
  apply le_antisymm
  · let P : Matrix X T K := Matrix.of fun x t => if f x = t.val then 1 else 0
    let Q : Matrix T Y K := Matrix.of fun t y => if t.val = g y then 1 else 0
    have eq : compatible K f g = P * Q := by
      ext x y
      rw [Matrix.mul_apply]
      by_cases h : f x = g y
      · let t : T := ⟨f x,⟨x,rfl⟩,⟨y,h.symm⟩⟩
        rw [Finset.sum_eq_single t]
        · simp [P,Q,t,h,compatible]
        · intro u _ ne
          have a : f x ≠ u.val := fun w => ne (Subtype.ext w.symm)
          simp [P,a]
        simp
      rw [Finset.sum_eq_zero]
      · simp [compatible,h]
      intro u _
      by_cases a : f x = u.val
      · have b : u.val ≠ g y := a ▸ h
        simp [Q,b]
      simp [P,a]
    rw [eq]
    exact (Matrix.rank_mul_le_left P Q).trans P.rank_le_card_width
  have eq : (compatible K f g).submatrix l r = 1 := by
    ext t u
    rw [Matrix.one_apply]
    by_cases h : t = u
    · simp [compatible,hl,hr,h]
    have ne : t.val ≠ u.val := fun e => h (Subtype.ext e)
    simp [compatible,hl,hr,h,ne]
  have le := Matrix.rank_submatrix_le (compatible K f g) l r
  rw [eq,Matrix.rank_one] at le
  exact le

variable {O I J H : Type} [CommRing O] [Fintype J] [Fintype H] [Fintype O] [DecidableEq H]

open Classical in
def checkTable (p : Matrix I J O) (q : Matrix I H O) : Matrix (J → O) (H → O) K :=
  Matrix.of fun x y => if p *ᵥ x + q *ᵥ y = 0 then 1 else 0

theorem check_rank (p : Matrix I J O) (q : Matrix I H O) :
    (checkTable K p q).rank = Nat.card ↥(range p.mulVec ∩ range q.mulVec) := by
  classical
  have eq : checkTable K p q = compatible K p.mulVec (fun y => -(q *ᵥ y)) := by
    ext x y
    simp [checkTable,compatible,add_eq_zero_iff_eq_neg]
  have h : range (fun y => -(q *ᵥ y)) = range q.mulVec := by
    ext t
    constructor <;> rintro ⟨y,rfl⟩ <;> exact ⟨-y,by simp [Matrix.mulVec_neg]⟩
  rw [eq,compatibility_rank,h]

end HeightGeometry.Tower
