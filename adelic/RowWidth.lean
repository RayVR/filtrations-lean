import SparseCut

/-!
# Matrix tests with bounded row support

Only entries in s and zero may occur. A bound on the number of
nonzero entries applies to each row separately.
-/

noncomputable section
open Matrix
namespace HeightGeometry.Tower

variable {O I J K : Type} [CommRing O] {s : Set O} {m n : ℕ}

def RowWidth (s : Set O) (m : ℕ) (a : Matrix I J O) : Prop :=
  ∀ i, ∃ u : Finset J, u.card ≤ m ∧ ∀ j, a i j ≠ 0 → j ∈ u ∧ a i j ∈ s

theorem RowWidth.mono {a : Matrix I J O} (ha : RowWidth s m a) (h : m ≤ n) :
    RowWidth s n a := by
  intro i
  obtain ⟨u,k,e⟩ := ha i
  exact ⟨u,k.trans h,e⟩

theorem RowWidth.zero : RowWidth s m (0 : Matrix I J O) := by
  exact fun i => ⟨∅,Nat.zero_le m,fun j h => (h rfl).elim⟩

theorem RowWidth.one [DecidableEq I] (hs : 1 ∈ s) :
    RowWidth s 1 (1 : Matrix I I O) := by
  intro i
  refine ⟨{i},by simp,fun j h => ?_⟩
  by_cases e : i = j
  · subst j
    simp [hs]
  exact (h (Matrix.one_apply_ne e)).elim

theorem RowWidth.single [DecidableEq I] [DecidableEq J] (i : I) (j : J)
    {x : O} (hx : x ∈ s) : RowWidth s 1 (Matrix.single i j x) := by
  intro u
  refine ⟨{j},by simp,fun v h => ?_⟩
  by_cases e : i = u ∧ j = v
  · obtain ⟨rfl,rfl⟩ := e
    simp [hx]
  exact (h (by simp [e])).elim

theorem RowWidth.rows {a : Matrix I K O} {b : Matrix J K O}
    (ha : RowWidth s m a) (hb : RowWidth s m b) : RowWidth s m (a.fromRows b) := by
  rintro (i|j)
  · exact ha i
  · exact hb j

theorem RowWidth.cols {a : Matrix I J O} {b : Matrix I K O}
    (ha : RowWidth s m a) (hb : RowWidth s n b) : RowWidth s (m+n) (a.fromCols b) := by
  intro i
  obtain ⟨u,p,e⟩ := ha i
  obtain ⟨v,q,f⟩ := hb i
  refine ⟨u.disjSum v,by rw [Finset.card_disjSum]; exact Nat.add_le_add p q,?_⟩
  rintro (j|k) h
  · exact ⟨Finset.mem_disjSum.mpr (.inl ⟨j,(e j h).1,rfl⟩),(e j h).2⟩
  · exact ⟨Finset.mem_disjSum.mpr (.inr ⟨k,(f k h).1,rfl⟩),(f k h).2⟩

theorem RowWidth.blocks {L : Type} {a : Matrix I J O} {b : Matrix I K O}
    {c : Matrix L J O} {d : Matrix L K O}
    (ha : RowWidth s m a) (hb : RowWidth s n b) {r t : ℕ}
    (hc : RowWidth s r c) (hd : RowWidth s t d) (u : r+t ≤ m+n) :
    RowWidth s (m+n) (Matrix.fromBlocks a b c d) := by
  have e : Matrix.fromBlocks a b c d =
      (a.fromCols b).fromRows (c.fromCols d) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [e]
  exact (ha.cols hb).rows ((hc.cols hd).mono u)

theorem sparseCut_width [DecidableEq I] [DecidableEq J] {h : Matrix I K O}
    {c : Matrix K J O} {D : Matrix K K O} (hs : 1 ∈ s)
    (hh : RowWidth s 1 h) (hc : RowWidth s 1 c) (hd : RowWidth s 2 D) :
    RowWidth s 3 (sparseCut h c D) := by
  have a : RowWidth s 2 (cutMatrix (0 : Matrix I J O)) := by
    apply RowWidth.rows
    · exact (((RowWidth.zero (m := 0)).cols (RowWidth.zero (m := 0))).cols
        (RowWidth.one hs)).mono (by decide)
    · exact ((RowWidth.one hs).cols (RowWidth.one hs)).cols (RowWidth.zero (m := 0))
  exact (a.cols (hh.rows RowWidth.zero)).rows
    (((hc.cols (RowWidth.zero (m := 0))).cols (RowWidth.zero (m := 0))).cols hd)

end HeightGeometry.Tower
