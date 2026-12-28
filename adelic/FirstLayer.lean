import SliceMeet

/-!
# The length of the image in the first layer

The other layers form a submodule. Their intersection
with a meet is the meet of the two intersections.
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

variable (y x : RealFiltration (M.Sub I))

def first (Y : Q(m)) : ℝ := val (layer 0 1 Y.1) - val (P.ball 1 I)

theorem first_mono {Y Z : Q(m)} (h : Y ≤ Z) : first Y ≤ first Z :=
  sub_le_sub (val_mono ((isLax_layer 0 1).monotone
    (Subquotient.coe_le_coe.2 h))) le_rfl

theorem first_val (Y : Q(m)) :
    first Y = val (Y.1 ⊔ P.ball 1 I) - val (P.ball 1 I) := by
  have u : Y.1 ≤ P.ball 0 I := Y.2.2
  rw [first,val_layer,Nat.cast_zero,sup_eq_right.mpr u,val_ball]
  simp

theorem first_one (Y : Q(1)) : first Y = val Y := by
  have l : P.ball 1 I ≤ Y.1 := by simpa using (show P.ball (1:ℕ) I ≤ Y.1 from Y.2.1)
  have e : val Y.1 = (1:ℕ) * val Y + val (P.ball (1:ℕ) I) := Subquotient.val_coe Y
  rw [first_val,sup_eq_left.mpr l,e]
  simp

theorem tail_inf (le : 1 + n ≤ n+1) (Y Z : Q(n+1)) :
    slice le (Y ⊓ Z) = slice le Y ⊓ slice le Z := by
  have v (X : Q(n+1)) : (slice le X).1 =
      P.ball 0 I ⊓ (P.twist (-(1:ℕ):ℤ)).app X.1 := by
    change layer 1 n X.1 = _
    rw [layer_eq,Nat.add_comm 1 n,sup_eq_left.mpr (show P.ball (n+1:ℕ) I ≤ X.1 from X.2.1)]
  apply Subtype.ext
  rw [v,meet_value,Hom.app_inf,meet_value,v,v,inf_inf_distrib_left]

theorem first_split (le : 1 + n ≤ n+1) (Y : Q(n+1)) :
    ((n+1:ℕ):ℝ) * val Y - n * val (slice le Y) = first Y := by
  have e : val Y.1 = ((n+1:ℕ):ℝ) * val Y + val (P.ball (n+1:ℕ) I) :=
    Subquotient.val_coe Y
  have u : val (layer 1 n Y.1) = n * val (slice le Y) + val (P.ball n I) :=
    Subquotient.val_coe (slice le Y)
  rw [val_layer,Nat.add_comm 1 n,sup_eq_left.mpr
    (show P.ball (n+1:ℕ) I ≤ Y.1 from Y.2.1),Nat.cast_one] at u
  rw [first_val,val_ball]
  rw [val_ball] at e u
  push_cast at e u ⊢
  linarith only [e,u]

end HeightGeometry.Tower
