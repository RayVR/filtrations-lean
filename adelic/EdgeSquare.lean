import EdgeBounds

/-!
# An inequality between opposite row and column pairs

Two copies of one row and one column give a lower bound
for the rank of a rectangle. Convexity gives an upper bound.
-/

noncomputable section
open Matrix Discrete Discrete.PartitionProfile Real Set Filter Topology
open scoped NNReal

namespace HeightGeometry.Edge

variable {O : Type} [CommRing O] (N : Gaussian.GaussianRank O)
open Gaussian

variable (g : LocalPerm)
local notation "V" => ((Site →₀ ℝ) × ℝ)
local notation "J" => (Unit ⊕ Unit)


theorem square_lower (r s x y : V) :
    cols N g r x y + rows N g r s y ≤ square N g r s x y + single N g r y := by
  let b := fun _ : Unit => frame g (flip r)
  let c := frame g ∘ two (flip r) (flip s)
  let a := fun _ : Unit => frame g y
  let d := frame g ∘ two x y
  have h : N.rankAllOnes c a + N.rankAllOnes b d ≤
      N.rankAllOnes (Sum.elim c b) (Sum.elim a d) + N.rankAllOnes b a := by
    convert N.add_le_rank_fromBlocks_add c b a d (.of 1) (.of 1) (.of 1) (.of 1)
    simp [← Matrix.ext_iff]
  rw [add_comm] at h
  refine h.trans (add_le_add_left (N.rankAllOnes_mono ?_ ?_) _)
  · rintro (i|i)
    · exact ⟨i,le_rfl⟩
    exact ⟨Sum.inl i,le_rfl⟩
  rintro (i|i)
  · exact ⟨Sum.inr i,le_rfl⟩
  exact ⟨i,le_rfl⟩

theorem square_other (r s x y : V) :
    cols N g s x y + rows N g r s x ≤ square N g r s x y + single N g s x := by
  rw [cols_swap,rows_swap]
  refine (square_lower N g s r y x).trans (add_le_add_left (N.rankAllOnes_mono ?_ ?_) _)
  · exact fun i => ⟨i.swap,by cases i <;> exact le_rfl⟩
  exact fun i => ⟨i.swap,by cases i <;> exact le_rfl⟩

theorem square_convex (r s x y r' s' x' y' : V) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (eq : a+b = 1) :
    square N g (a • r+b • r') (a • s+b • s') (a • x+b • x') (a • y+b • y') ≤
      a * square N g r s x y + b * square N g r' s' x' y' := by
  let p := (two (flip r) (flip s),two x y)
  let q := (two (flip r') (flip s'),two x' y')
  let m : Matrix J J O := .of fun _ _ => 1
  have le := (N.convexOn_prod (fun _ : J => g) (fun _ : J => g) m).2
    (show p ∈ Set.univ from trivial) (show q ∈ Set.univ from trivial) ha hb eq
  change N.rank (frames (fun _ => g) (a • p+b • q).1)
    (frames (fun _ => g) (a • p+b • q).2) m ≤ _ at le
  have e : a • p+b • q =
      (two (flip (a • r+b • r')) (flip (a • s+b • s')),
        two (a • x+b • x') (a • y+b • y')) := by
    apply Prod.ext <;> funext i <;> cases i <;> simp [p,q,flip,two,add_comm]
  rw [e] at le
  exact le

end HeightGeometry.Edge
