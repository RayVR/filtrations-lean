import EdgeRows

/-!
# A pair rank lies between the maximum and the sum

The two bounds use a submatrix and a diagonal matrix.
At equal labels the pair has the rank of a single entry.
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


theorem cols_lower (r x y : V) : laplace (r+x) ≤ cols N g r x y := by
  rw [← entry N g]
  exact N.rankAllOnes_mono (by simp) (fun i => ⟨Sum.inl i,le_rfl⟩)

theorem rows_lower (r s x : V) : laplace (r+x) ≤ rows N g r s x := by
  rw [← entry N g]
  exact N.rankAllOnes_mono (fun i => ⟨Sum.inl i,le_rfl⟩) (by simp)

theorem cols_upper (r x y : V) : cols N g r x y ≤ laplace (r+x) + laplace (r+y) := by
  let b : J → Label := fun _ => frame g (flip r)
  let a := frame g ∘ two x y
  let p : Matrix Unit J O := .of fun _ _ => 1
  have le := N.rank_mul_mul_le (1 : Matrix J J O) (p := p) (q := 1)
    (b := b) (b' := fun _ => frame g (flip r)) (a := a) (a' := a)
    Matrix.RespectsLabels.const (Matrix.RespectsLabels.one le_rfl)
  rw [Matrix.mul_one,Matrix.mul_one,N.toSylvesterRank.rank_one] at le
  change N.rank _ _ p ≤ _
  rw [← entry N g,← entry N g r y]
  simpa [single,GaussianRank.rankAllOnes,Fintype.sum_sum_type,two,a,b,← Matrix.ext_iff,
    show (1 : Matrix Unit Unit O) = .of (fun _ _ => 1) by ext; simp] using le

theorem rows_upper (r s x : V) : rows N g r s x ≤ laplace (r+x) + laplace (s+x) := by
  refine (N.rank_const_le g (two (flip r) (flip s)) x _).trans ?_
  simp [Fintype.sum_sum_type,two,flip,laplace,add_comm]

theorem cols_same (r x : V) : cols N g r x x = laplace (r+x) := by
  refine le_antisymm ?_ (cols_lower N g _ _ _)
  rw [← entry N g]
  exact N.rankAllOnes_mono (by simp) (fun i => ⟨(),by cases i <;> exact le_rfl⟩)

theorem rows_same (r x : V) : rows N g r r x = laplace (r+x) := by
  refine le_antisymm ?_ (rows_lower N g _ _ _)
  rw [← entry N g]
  exact N.rankAllOnes_mono (fun i => ⟨(),by cases i <;> exact le_rfl⟩) (by simp)

theorem square_cols (r x y : V) : square N g r r x y = cols N g r x y := by
  refine le_antisymm ?_ ?_
  · exact N.rankAllOnes_mono (fun i => ⟨(),by cases i <;> exact le_rfl⟩) (fun i => ⟨i,le_rfl⟩)
  exact N.rankAllOnes_mono (fun i => ⟨Sum.inl i,le_rfl⟩) (fun i => ⟨i,le_rfl⟩)

theorem square_rows (r s x : V) : square N g r s x x = rows N g r s x := by
  refine le_antisymm ?_ ?_
  · exact N.rankAllOnes_mono (fun i => ⟨i,le_rfl⟩) (fun i => ⟨(),by cases i <;> exact le_rfl⟩)
  exact N.rankAllOnes_mono (fun i => ⟨i,le_rfl⟩) (fun i => ⟨Sum.inl i,le_rfl⟩)

end HeightGeometry.Edge
