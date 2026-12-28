import GraphContact
import LayerDimension

/-!
# The rank deficit of an image after adding a ball

An error modulo the ball of depth n does not
depend on the ambient precision m at or beyond n.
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

open scoped NNReal
open Matrix

variable {J : Type} [Fintype J]

theorem image_lattice (p : Matrix I J O) (U : M.Sub J) (n : ℕ) [NeZero n] :
    (((L.reduction n).app U).map p).1 =
      (L.lattice U n).mapSup (p.mapAlgebraMap R) (P.ball n I) :=
  L.coe_map_reductionAlong (σ := .id O) n rfl p U

theorem add_ball (p : Matrix I J O) (U : M.Sub J) (h : n ≤ m) :
    (((L.reduction m).app U).map p ⊔ (P.adicFiltration O I m).step (-(m:ℝ)+n)).1 =
      (((L.reduction n).app U).map p).1 := by
  rw [join_value,layer_step h,image_lattice,image_lattice]
  exact (L.isRay U).mapSup_sup_ball _ isRay_ball h

theorem deficit (Y : Q(n)) :
    n * (Fintype.card I - dim Y) = -val Y.1 := by
  have e : val Y.1 = n * dim Y + val (P.ball n I) := Subquotient.val_coe Y
  rw [e,val_ball,Int.cast_natCast]
  ring

theorem deficit_cap (p : Matrix I J O) (U : M.Sub J) (h : n ≤ m) :
    m * (Fintype.card I -
      dim (((L.reduction m).app U).map p ⊔ (P.adicFiltration O I m).step (-(m:ℝ)+n))) =
      L.truncatedIndex p U n +
        n * (Fintype.card I - dim (U.map (p.mapAlgebraMap K))) := by
  rw [deficit,add_ball L p U h,← deficit,length_image]
  ring

end HeightGeometry.Tower
