import New.Model.Gaussian.Rank.Tails

/-!
# Row and column inequalities for a labelled matrix of ones

Write a row label with the opposite coefficient so that
the coordinates of an entry add. The singleton value is
the Laplace transform in that frame.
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


/-- Transpose the matrix and reverse the order of its diagonal blocks. -/
def dual {Λ : Type} [Preorder Λ] (R : SylvesterRank O Λ) : SylvesterRank O Λ where
  rank b a m := R.rank a b mᵀ
  rank_mul_mul_le m p q hp hq := by
    rw [transpose_mul,transpose_mul,← Matrix.mul_assoc]
    exact R.rank_mul_mul_le _ (by rwa [transpose_transpose]) hp
  rank_sum_le b a m := by
    rw [transpose_sum]
    exact R.rank_sum_le _ _ _
  sum_le_rank {_ _ _ _ n} b a m c c' h := by
    have le := R.sum_le_rank a b mᵀ (fun j => (c' j).rev) (fun i => (c i).rev)
      fun j i ne => Fin.rev_le_rev.mpr (h i j ne)
    rw [← Equiv.sum_comp (Fin.revPerm (n := n))] at le
    convert le using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    ext
    simp [and_comm]

/-- Change the sign convention on the coefficients of a row. -/
def flip (x : V) : V := (-x.1,x.2)

/-- A pair of labels in a common frame. -/
def two (x y : V) : J → V := Sum.elim (fun _ => x) (fun _ => y)

def single (r x : V) : ℝ :=
  N.rankAllOnes (fun _ : Unit => frame g (flip r)) (fun _ : Unit => frame g x)

def cols (r x y : V) : ℝ :=
  N.rankAllOnes (fun _ : Unit => frame g (flip r)) (frame g ∘ two x y)

def rows (r s x : V) : ℝ :=
  N.rankAllOnes (frame g ∘ two (flip r) (flip s)) (fun _ : Unit => frame g x)

def square (r s x y : V) : ℝ :=
  N.rankAllOnes (frame g ∘ two (flip r) (flip s)) (frame g ∘ two x y)

theorem entry (r x : V) : single N g r x = laplace (r+x) := by
  unfold single GaussianRank.rankAllOnes
  rw [show (of fun _ _ => (1:O) : Matrix Unit Unit O) = 1 by ext; simp,
    N.rank_frame_one]
  simp [flip,add_comm]
  rfl

theorem cols_swap (r x y : V) : cols N g r x y = cols N g r y x := by
  have le (x y : V) : cols N g r x y ≤ cols N g r y x :=
    N.rankAllOnes_mono (by simp) (fun i => ⟨i.swap,by cases i <;> exact le_rfl⟩)
  exact le_antisymm (le x y) (le y x)

theorem rows_swap (r s x : V) : rows N g r s x = rows N g s r x := by
  have le (r s : V) : rows N g r s x ≤ rows N g s r x :=
    N.rankAllOnes_mono (fun i => ⟨i.swap,by cases i <;> exact le_rfl⟩) (by simp)
  exact le_antisymm (le r s) (le s r)

theorem cols_triangle (r x y z : V) :
    single N g r y + cols N g r x z ≤ cols N g r x y + cols N g r y z := by
  rw [cols_swap N g r y z]
  unfold cols single two GaussianRank.rankAllOnes
  convert N.add_rank_fromCols_le _ (fun _ : Unit => frame g x) (fun _ : Unit => frame g z)
    (.of 1) (fun _ : Unit => frame g y) (.of 1) _ <;> simp [← Matrix.ext_iff,funext_iff]

theorem rows_triangle (r s t x : V) :
    single N g s x + rows N g r t x ≤ rows N g r s x + rows N g s t x := by
  rw [rows_swap N g s t]
  unfold rows single two GaussianRank.rankAllOnes
  have h := (dual N.toSylvesterRank).add_rank_fromCols_le
    (fun _ : Unit => frame g x) (fun _ : Unit => frame g (flip r))
    (fun _ : Unit => frame g (flip t)) (.of 1) (fun _ : Unit => frame g (flip s)) (.of 1) (.of 1)
  simp only [dual] at h
  convert h using 3 <;> simp [← Matrix.ext_iff,funext_iff]
  exact fun _ => rfl

end HeightGeometry.Edge
