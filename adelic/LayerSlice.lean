import LayerCut

/-!
# A layer as a map on submodules

Use the unnormalized lengths to compare distances.
The target metric can be divided by the source depth
to apply the filtration map for contractions.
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

variable (le : s + n ≤ m)
include le

def slice : BoundedOrderHom Q(m) Q(n) where
  toFun X := ⟨layer s n X.1,layer_mem_Icc ..⟩
  monotone' _ _ h := Subquotient.coe_le_coe.1 ((isLax_layer s n).monotone
    (Subquotient.coe_le_coe.2 h))
  map_top' := Subtype.ext (by
    change layer s n (P.ball 0 I) = P.ball 0 I
    rw [layer_ball]
    exact congrArg (P.ball · I) (by omega))
  map_bot' := Subtype.ext (by
    change layer s n (P.ball m I) = P.ball n I
    rw [layer_ball]
    exact congrArg (P.ball · I) (by omega))

theorem slice_dist (X Y : Q(m)) :
    n * dist (slice le X) (slice le Y) ≤ m * dist X Y := by
  have f : dist (layer s n X.1) (layer s n Y.1) = n * dist (slice le X) (slice le Y) :=
    Subquotient.dist_coe (slice le X) (slice le Y)
  rw [← f]
  exact (layer_dist s n X.1 Y.1).trans_eq (Subquotient.dist_coe X Y)

theorem slice_bound (X Y : Q(m)) :
    dist (slice le X) (slice le Y) ≤ m * dist X Y := by
  have pos : 1 ≤ n := NeZero.one_le
  exact (le_mul_of_one_le_left dist_nonneg
    (by exact_mod_cast pos : (1:ℝ) ≤ n)).trans (slice_dist le X Y)

theorem slice_adic (a : ℝ) :
    slice le ((P.adicFiltration O I m).step a) =
      (P.adicFiltration O I n).step (a + ((m:ℝ)-s-n)) := by
  apply Subtype.ext
  change layer s n ((P.adicFiltration O I m).step a).1 = _
  rw [coe_step_adicFiltration,coe_step_adicFiltration,layer_ball,
    show a + ((m:ℝ)-s-n) = a + m - s - n by ring,Int.ceil_sub_natCast,
    Int.ceil_sub_natCast,Int.ceil_add_natCast]
  exact congrArg (P.ball · I) (by omega)

theorem slice_reduction (X : M.Sub I) :
    slice le ((L.reduction m).app X) = (L.reduction n).app X :=
  Subtype.ext ((L.isRay X).layer_eq le)

end HeightGeometry.Tower
