import ReesSlice

/-!
# Intersection length inside a layer

For a lattice between the boundary balls, a slice
loses just the intersection with the lower ball.
This term cancels on taking differences.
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

local notation "Q(" d ")" => ValuedModule.Sub (RankModule.toValuedModule (PlaceModule.adicQuotient O P d)) I
variable {m n s : ℕ} [NeZero m] [NeZero n]

theorem twisted (s n : ℕ) (Y : P.Sub I) :
    layer s n Y = (P.twist (-(s:ℤ))).app ((P.ball s I ⊓ Y) ⊔ P.ball (s+n : ℕ) I) := by
  rw [Hom.app_sup,Hom.app_inf,twist_ball,twist_ball,neg_add_cancel,Nat.cast_add,
    neg_add_cancel_left,layer]

variable (le : s + n ≤ m)
include le

theorem inside {Z : Q(m)} (h : Z.1 ∈ Icc (P.ball (s+n:ℕ) I) (P.ball s I)) :
    (slice le Z).1 = (P.twist (-(s:ℤ))).app Z.1 := by
  change layer s n Z.1 = _
  rw [twisted,inf_eq_right.mpr h.2,sup_eq_left.mpr h.1]

theorem slice_meet (Y Z : Q(m)) (h : Z.1 ∈ Icc (P.ball (s+n:ℕ) I) (P.ball s I)) :
    (slice le Y ⊓ slice le Z).1 =
      (P.twist (-(s:ℤ))).app ((Y.1 ⊓ Z.1) ⊔ P.ball (s+n:ℕ) I) := by
  rw [meet_value]
  change layer s n Y.1 ⊓ (slice le Z).1 = _
  rw [twisted,inside le h,← Hom.app_inf]
  apply congrArg
  rw [sup_comm,sup_inf_assoc_of_le _ h.1,inf_right_comm,inf_eq_right.mpr h.2,
    sup_comm,inf_comm Z.1]

theorem part_length (Y Z : Q(m)) (h : Z.1 ∈ Icc (P.ball (s+n:ℕ) I) (P.ball s I)) :
    (n:ℝ) * val (slice le Y ⊓ slice le Z) =
      val (Y.1 ⊓ Z.1) - val (Y.1 ⊓ P.ball (s+n:ℕ) I) := by
  have e : val (slice le Y ⊓ slice le Z).1 =
      n * val (slice le Y ⊓ slice le Z) + val (P.ball n I) :=
    Subquotient.val_coe (slice le Y ⊓ slice le Z)
  rw [slice_meet le Y Z h,val_twist,Int.cast_neg,Int.cast_natCast] at e
  have k := val_sup_add_val_inf (Y.1 ⊓ Z.1) (P.ball (s+n:ℕ) I)
  rw [inf_assoc,inf_eq_right.mpr h.1] at k
  rw [val_ball,Int.cast_natCast] at e
  rw [val_ball,Int.cast_natCast] at k
  have u : ((s+n:ℕ):ℝ) = s + (n:ℝ) := Nat.cast_add s n
  rw [u] at k
  linarith only [e,k]

end HeightGeometry.Tower
