import CompatibleStates
import WholeStates

/-!
# The actual unfolding of the code indicator

The rows assign values to S, and the columns assign
values to its complement. The coefficient field is
independent of the ring of symbols.
-/

noncomputable section
open Matrix Set
namespace HeightGeometry.Tower

variable {O I J : Type} [CommRing O] [Fintype J] (P : Matrix I J O) (S : Set J)

theorem column_range [Fintype S] :
    range (P.submatrix id (Subtype.val : S → J)).mulVec = range (restrictColumns P S).mulVec := by
  classical
  have eq (x : J → O) :
      (P.submatrix id (Subtype.val : S → J)) *ᵥ (fun j => x j.val) =
        (restrictColumns P S) *ᵥ x := by
    ext i
    let s := Finset.univ.filter (fun j => j ∈ S)
    have e := s.sum_subtype (p := fun j => j ∈ S) (F := ‹Fintype S›) (by simp [s]) (fun j => P i j * x j)
    simp only [mulVec,dotProduct,submatrix_apply,id_eq,← e,s,Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by
      by_cases h : j ∈ S <;> simp [restrictColumns,h]
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    let z (j : J) := if h : j ∈ S then x ⟨j,h⟩ else 0
    have e : (fun j : S => z j.val) = x := by ext j; simp [z]
    exact ⟨z,by rw [← eq,e]⟩
  rintro ⟨x,rfl⟩
  exact ⟨_,eq x⟩

variable (K : Type) [Field K] [Finite O]

open Classical in
def codeRank : ℕ :=
  let := Fintype.ofFinite O
  (checkTable K (P.submatrix id (Subtype.val : S → J))
    (P.submatrix id (Subtype.val : ↥Sᶜ → J))).rank

theorem code_rank : codeRank P S K =
    Nat.card ↥(range (restrictColumns P S).mulVec ∩ range (restrictColumns P Sᶜ).mulVec) := by
  classical
  unfold codeRank
  let := Fintype.ofFinite O
  dsimp only
  rw [check_rank,column_range,column_range]

end HeightGeometry.Tower
