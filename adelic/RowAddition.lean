import RowWidth

/-!
# Implementation of one subtraction

Write the old output as h E c x, where D E = E D = 1.
Adjoin z with equation h w + z = b x. If D w = c x, the
new output z equals (b − h E c) x. Each new row uses
at most two internal coordinates and one input.
-/

noncomputable section
open Matrix
namespace HeightGeometry.Tower

variable {O I J K : Type} [CommRing O] {s : Set O} {m n : ℕ}

def ByRows (s : Set O) (p : Matrix I J O) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (h : Matrix I K O)
    (c : Matrix K J O) (D E : Matrix K K O),
    D * E = 1 ∧ E * D = 1 ∧ h * E * c = p ∧
    RowWidth s 1 h ∧ RowWidth s 1 c ∧ RowWidth s 2 D

variable [Fintype I] [DecidableEq I]

theorem ByRows.zero (hs : 1 ∈ s) : ByRows s (0 : Matrix I J O) := by
  exact ⟨I,inferInstance,inferInstance,1,0,1,1,Matrix.one_mul _,Matrix.one_mul _,
    Matrix.mul_zero _,RowWidth.one hs,RowWidth.zero,(RowWidth.one hs).mono (by decide)⟩

theorem ByRows.sub {p b : Matrix I J O} (hs : 1 ∈ s)
    (hp : ByRows s p) (hb : RowWidth s 1 b) : ByRows s (b-p) := by
  obtain ⟨K,_,_,h,c,D,E,de,ed,rfl,hh,hc,hd⟩ := hp
  let h' := (0 : Matrix I K O).fromCols (1 : Matrix I I O)
  let D' := Matrix.fromBlocks D (0 : Matrix K I O) h 1
  let E' := Matrix.fromBlocks E (0 : Matrix K I O) (-(h*E)) 1
  refine ⟨K ⊕ I,inferInstance,inferInstance,h',c.fromRows b,D',E',?_,?_,?_,?_,
    hc.rows hb,hd.blocks (RowWidth.zero (m := 0)) hh (RowWidth.one hs) (by decide)⟩
  · simp [D',E',Matrix.fromBlocks_multiply,de]
  · simp [D',E',Matrix.fromBlocks_multiply,Matrix.mul_assoc,ed]
  · have e : E' = (E.fromCols (0 : Matrix K I O)).fromRows
        ((-(h * E)).fromCols (1 : Matrix I I O)) := by
      ext i j
      cases i <;> cases j <;> rfl
    rw [e,show h' = (0 : Matrix I K O).fromCols (1 : Matrix I I O) from rfl,
      fromCols_mul_fromRows,Matrix.zero_mul,zero_add,Matrix.one_mul,fromCols_mul_fromRows,
      Matrix.one_mul,Matrix.neg_mul,add_comm,sub_eq_add_neg]
  · exact (RowWidth.zero (m := 0)).cols (RowWidth.one hs)

end HeightGeometry.Tower
