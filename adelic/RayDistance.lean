import New.Foundations.Place.Ray

/-!
# Reduction to a smaller depth contracts distances

A ray has identical layers of each thickness.
For two rays the unnormalized distance is superadditive
in the depth. Division by the depth gives the comparison
between a depth and any of its multiples.
-/

noncomputable section
open MetricLattice PlaceModule ValuedModule
namespace JetGeometry

variable {R : Type} [CommRing R] {P : PlaceModule R} {ι : Type} [Fintype ι]
  {A B : ℕ → P.Sub ι} (a : IsRay A) (b : IsRay B)
include a b

theorem ray_distance_add (m n : ℕ) :
    dist (A m) (B m) + dist (A n) (B n) ≤ dist (A (m+n)) (B (m+n)) := by
  let U (k) := A k ⊔ B k
  have le : U n ≤ layer m n (U (m+n)) := by
    have one := (isLax_layer (P := P) m n).monotone
      (show A (m+n) ≤ U (m+n) from le_sup_left)
    have two := (isLax_layer (P := P) m n).monotone
      (show B (m+n) ≤ U (m+n) from le_sup_right)
    rw [a.layer_eq le_rfl] at one
    rw [b.layer_eq le_rfl] at two
    exact sup_le one two
  have trunc : U (m+n) ⊔ P.ball m ι = U m := by
    unfold U
    rw [sup_assoc,b.sup_ball le_self_add,← a.sup_ball (le_self_add : m ≤ m+n)]
    rw [sup_assoc,sup_eq_right.mpr (b.mem_Icc m).1]
  have deep : P.ball (m+n : ℕ) ι ≤ U (m+n) := le_sup_of_le_left (a.mem_Icc _).1
  have vol := val_mono le
  rw [val_layer,sup_eq_left.mpr deep,trunc] at vol
  have eq (k) : dist (A k) (B k) = 2 * val (U k) -
      k * (val (A 1) + val (B 1)) := by
    rw [dist_eq_val_add_sub]
    have r := val_sup_add_val_inf (A k) (B k)
    unfold U
    rw [mul_add,← a.val_eq,← b.val_eq]
    linarith only [r]
  rw [eq,eq,eq,Nat.cast_add]
  linarith only [vol]

theorem ray_distance_mul (k n : ℕ) : k * dist (A n) (B n) ≤ dist (A (k*n)) (B (k*n)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact (add_le_add_left ih _).trans (ray_distance_add a b _ _)

end JetGeometry
