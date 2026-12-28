import EdgeShift

/-!
# Exact subdivision from a two by two matrix

Use labels that give the two ends and two copies of the
midpoint. The two block inequalities add to the sum of
the two triangle inequalities, in the reverse direction.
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


theorem C_triangle (x y z : V) :
    laplace y + joinC N g x z ≤ joinC N g x y + joinC N g y z := by
  simpa only [entry,zero_add,joinC] using cols_triangle N g 0 x y z

theorem R_triangle (x y z : V) :
    laplace y + joinR N g x z ≤ joinR N g x y + joinR N g y z := by
  simpa only [entry,add_zero,joinR] using rows_triangle N g x y z 0

theorem C_midpoint (x d : V) :
    laplace (d+x) + joinC N g x (d+(d+x)) =
      joinC N g x (d+x) + joinC N g (d+x) (d+(d+x)) := by
  have top := square_convex N g 0 0 x (d+(d+x)) 0 (d+d) x x
    one_half_pos.le one_half_pos.le (add_halves 1)
  rw [show (1/2:ℝ) • (0:V) + (1/2:ℝ) • (0:V) = 0 by module,
    show (1/2:ℝ) • (0:V) + (1/2:ℝ) • (d+d) = d by module,
    show (1/2:ℝ) • x + (1/2:ℝ) • x = x by module,
    show (1/2:ℝ) • (d+(d+x)) + (1/2:ℝ) • x = d+x by module,
    square_cols,square_rows,shift_cols,shift_rows,add_assoc d d x,zero_add,zero_add] at top
  have a := square_lower N g 0 d x (d+x)
  have b := square_other N g 0 d x (d+x)
  simp only [shift_cols,shift_rows,entry,zero_add] at a b
  refine le_antisymm (C_triangle N g x _ _) ?_
  linarith only [top,a,b,R_triangle N g x (d+x) (d+(d+x))]

/-- The excess of the pair over the first entry. -/
def rise (x y : V) : ℝ := joinC N g x y - laplace x

theorem rise_nn (x y : V) : 0 ≤ rise N g x y :=
  sub_nonneg.mpr (by simpa only [zero_add,joinC] using cols_lower N g 0 x y)

theorem rise_upper (x y : V) : rise N g x y ≤ laplace y := by
  unfold rise joinC
  have h := cols_upper N g 0 x y
  rw [zero_add,zero_add] at h
  linarith only [h]

theorem rise_triangle (x y z : V) :
    rise N g x z ≤ rise N g x y + rise N g y z := by
  unfold rise
  linarith only [C_triangle N g x y z]

theorem rise_midpoint (x d : V) :
    rise N g x (d+(d+x)) = rise N g x (d+x) + rise N g (d+x) (d+(d+x)) := by
  unfold rise
  linarith only [C_midpoint N g x d]

theorem rise_convex (x y z : V) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (eq : a+b=1) : rise N g x (a • y+b • z) ≤ a*rise N g x y+b*rise N g x z := by
  have le := square_convex N g 0 0 x y 0 0 x z ha hb eq
  have xx : a • x+b • x = x := by
    calc
      _ = (a+b) • x := by module
      _ = x := by rw [eq,one_smul]
  simp only [smul_zero,add_zero,xx,square_cols] at le
  unfold rise joinC
  linarith only [le,congrArg (· * laplace x) eq]

end HeightGeometry.Edge
