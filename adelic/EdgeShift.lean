import EdgeSquare

/-!
# Translation in a common frame

Add a vector to every row and subtract it from every column.
Every entry retains its value. A pair rank is convex along
this line and bounded by the sum of the entries.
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


theorem small_weight {x y C : ℝ}
    (h : ∀ b : ℝ, 0 < b → b ≤ 1 → y ≤ (1-b)*x+b*C) : y ≤ x := by
  have cont : Continuous (fun b : ℝ => (1-b)*x+b*C) := by fun_prop
  have lim : Tendsto (fun b : ℝ => (1-b)*x+b*C) (𝓝[>] 0) (𝓝 x) := by
    simpa using (cont.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  refine le_of_tendsto_of_tendsto tendsto_const_nhds lim ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one' ℝ))] with b pos small
  exact h b pos (le_of_lt small)

theorem move_vector (x d : V) {b : ℝ} (pos : 0 < b) :
    (1-b) • x + b • (x+b⁻¹ • d) = x+d := by
  rw [smul_add,smul_inv_smul₀ pos.ne']
  module

theorem cols_shift_le (r x y d : V) :
    cols N g (r+d) (x+-d) (y+-d) ≤ cols N g r x y := by
  apply small_weight (C := laplace (r+x) + laplace (r+y))
  intro b pos small
  have le := square_convex N g r r x y (r+b⁻¹ • d) (r+b⁻¹ • d)
    (x+b⁻¹ • (-d)) (y+b⁻¹ • (-d)) (sub_nonneg.mpr small) pos.le (sub_add_cancel 1 b)
  simp only [square_cols,move_vector _ _ pos] at le
  refine le.trans (add_le_add_right (mul_le_mul_of_nonneg_left ((cols_upper N g _ _ _).trans ?_) pos.le) _)
  rw [show r+b⁻¹ • d+(x+b⁻¹ • (-d)) = r+x by module,
    show r+b⁻¹ • d+(y+b⁻¹ • (-d)) = r+y by module]

theorem rows_shift_le (r s x d : V) :
    rows N g (r+d) (s+d) (x+-d) ≤ rows N g r s x := by
  apply small_weight (C := laplace (r+x) + laplace (s+x))
  intro b pos small
  have le := square_convex N g r s x x (r+b⁻¹ • d) (s+b⁻¹ • d)
    (x+b⁻¹ • (-d)) (x+b⁻¹ • (-d)) (sub_nonneg.mpr small) pos.le (sub_add_cancel 1 b)
  simp only [square_rows,move_vector _ _ pos] at le
  refine le.trans (add_le_add_right (mul_le_mul_of_nonneg_left ((rows_upper N g _ _ _).trans ?_) pos.le) _)
  rw [show r+b⁻¹ • d+(x+b⁻¹ • (-d)) = r+x by module,
    show s+b⁻¹ • d+(x+b⁻¹ • (-d)) = s+x by module]

def joinC (x y : V) : ℝ := cols N g 0 x y

def joinR (x y : V) : ℝ := rows N g x y 0

theorem shift_cols (r x y : V) : cols N g r x y = joinC N g (r+x) (r+y) := by
  unfold joinC
  apply le_antisymm
  · simpa [add_comm,add_left_comm,add_assoc] using cols_shift_le N g 0 (r+x) (r+y) r
  simpa [add_comm,add_left_comm,add_assoc] using cols_shift_le N g r x y (-r)

theorem shift_rows (r s x : V) : rows N g r s x = joinR N g (r+x) (s+x) := by
  unfold joinR
  apply le_antisymm
  · simpa using rows_shift_le N g (r+x) (s+x) 0 (-x)
  simpa using rows_shift_le N g r s x x

end HeightGeometry.Edge
