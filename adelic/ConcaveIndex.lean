import GraphReduction

/-!
# The truncated index is concave in the depth

Fix the width of a layer. At a later depth the reduction
of the kernel imposes more conditions. This proof requires
no decomposition into elementary divisors.
-/

noncomputable section
open MeasureTheory Filter Topology Set ValuedModule RankModule MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone
open scoped RealInnerProductSpace CatZeroCone

namespace HeightGeometry.Tower
variable {O K R I : Type} [CommRing O] [CommRing K] [Algebra O K]
  [CommRing R] [Algebra O R] [Fintype I]
  {M : RankModule K} {P : PlaceModule R}
  (L : P.IntegralStructure O M)

open Matrix
variable {J : Type} [Fintype J] (p : Matrix I J O) (S : M.Sub J)
local notation "i(" n ")" => (truncatedIndex L p S n)

theorem index_increments (m : ℕ) : Antitone (fun k => i(m+k) - i(k)) := by
  intro a b h
  dsimp only
  rw [truncatedIndex_add_sub,truncatedIndex_add_sub]
  apply sub_le_sub _ le_rfl
  exact val_mono (sup_le_sup (Sub.infComap_mono
    (le_sup_left.trans_eq ((L.isRay S).sup_ball (Nat.add_le_add_left h m)))
    (ball_antitone (by exact_mod_cast Nat.add_le_add_left h m))) le_rfl)

theorem index_subadd (m k : ℕ) : i(m+k) ≤ i(m) + i(k) := by
  have h := index_increments L p S m (Nat.zero_le k)
  dsimp only at h
  rw [Nat.add_zero] at h
  exact sub_le_iff_le_add.mp (h.trans (sub_le_self _ (L.truncatedIndex_nonneg ..)))

theorem index_secant (k : ℕ) : (k:ℝ) * (i(k+1) - i(k)) ≤ i(k) := by
  induction k with
  | zero => simpa using L.truncatedIndex_nonneg p S 0
  | succ k ih =>
    have h := index_increments L p S 1 (Nat.le_succ k)
    dsimp only [Nat.succ_eq_add_one] at h
    rw [Nat.add_comm 1 (k+1),Nat.add_comm 1 k] at h
    push_cast
    linarith only [ih,h,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]

theorem normalized_index (n m : ℕ) (h : n ≤ m) :
    (n:ℝ) * i(m) ≤ (m:ℝ) * i(n) := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k le ih =>
    by_cases z : k = 0
    · subst k
      rw [Nat.eq_zero_of_le_zero le]
      simpa using L.truncatedIndex_nonneg p S 0
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero z) : (0:ℝ) < k)
    rw [Nat.cast_succ]
    have d := index_secant L p S k
    linarith only [ih,mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α := ℝ) n)]

theorem image_grows {n m : ℕ} [NeZero n] [NeZero m] (h : n ≤ m) :
    dim (((L.reduction n).app S).map p) ≤ dim (((L.reduction m).app S).map p) := by
  have e := normalized_index L p S n m h
  rw [length_image,length_image] at e
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (n:ℝ)*m from
    mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) (Nat.cast_pos.mpr (NeZero.pos m)))
  linarith only [e]

theorem onto_higher {m : ℕ} [NeZero m]
    (h : ((L.reduction 1).app S).map p = ⊤) :
    ((L.reduction m).app S).map p = ⊤ := by
  have e := image_grows L p S (show 1 ≤ m from NeZero.pos m)
  rw [h,dim_top] at e
  exact MetricLattice.eq_of_le_of_val_le le_top (dim_top.trans_le e)

end HeightGeometry.Tower
