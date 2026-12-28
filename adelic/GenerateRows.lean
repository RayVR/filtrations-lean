import RowAddition

/-!
# Construction of all matrices from bounded rows

The increments that work for every initial state form an additive
subgroup. Each elementary matrix with an allowed coefficient belongs
to it. Additive generation therefore suffices for every finite system.
-/

noncomputable section
open Matrix
namespace HeightGeometry.Tower

variable {O I J K : Type} [CommRing O] {s : Set O} {m n : ℕ}
variable [Fintype I] [DecidableEq I]

theorem ByRows.increment {p b : Matrix I J O} (hs : 1 ∈ s)
    (hp : ByRows s p) (hb : RowWidth s 1 b) :
    ByRows s (p+b) ∧ ByRows s (p-b) := by
  have n := ByRows.sub hs hp RowWidth.zero
  have m := ByRows.sub hs hp hb
  constructor
  · simpa only [zero_sub,sub_neg_eq_add,add_comm b p] using ByRows.sub hs n hb
  · simpa only [zero_sub,neg_sub] using ByRows.sub hs m RowWidth.zero

theorem rows_of_generators [Fintype J] [DecidableEq J] (hs : 1 ∈ s)
    (gen : AddSubgroup.closure s = ⊤) (p : Matrix I J O) : ByRows s p := by
  let G : AddSubgroup (Matrix I J O) := {
    carrier := {b | ∀ r, ByRows s r → ByRows s (r+b) ∧ ByRows s (r-b)}
    zero_mem' := fun r hr => by simpa using And.intro hr hr
    add_mem' := by
      intro a b ha hb r hr
      exact ⟨by rw [← add_assoc]; exact (hb _ (ha r hr).1).1,
        by rw [← sub_sub]; exact (hb _ (ha r hr).2).2⟩
    neg_mem' := by
      intro a ha r hr
      rw [sub_neg_eq_add,← sub_eq_add_neg]
      exact (ha r hr).symm }
  have elt (i : I) (j : J) (x : O) : Matrix.single i j x ∈ G := by
    have hx : x ∈ AddSubgroup.closure s := by rw [gen]; trivial
    induction hx using AddSubgroup.closure_induction with
    | mem a ha => exact fun _ hr => ByRows.increment hs hr (RowWidth.single i j ha)
    | zero => simp
    | add a b _ _ ra rb => rw [Matrix.single_add]; exact G.add_mem ra rb
    | neg a _ ha => rw [← Matrix.single_neg]; exact G.neg_mem ha
  have g : p ∈ G := by
    rw [matrix_eq_sum_single p]
    exact G.sum_mem fun i _ => G.sum_mem fun j _ => elt i j (p i j)
  simpa only [zero_add] using (g 0 (ByRows.zero hs)).1

end HeightGeometry.Tower
