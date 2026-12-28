import BallDeficit

/-!
# A kernel at higher precision

Work first at depth n+k and retain the first n layers.
The error is exactly the increase in the truncated index.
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

variable {H : Type} [Fintype H] {k : ℕ}


theorem kernel_lattice (p : Matrix I J O) (U : M.Sub J) (n : ℕ) [NeZero n] :
    (((L.reduction n).app U).infKer p).1 =
      (L.lattice U n).infComap (p.mapAlgebraMap R) (P.ball n I) :=
  Subquotient.coe_infComap (t' := p.mapAlgebraMap R) (by rfl)

theorem kernel_tail (p : Matrix I J O) (U : M.Sub J) (n k : ℕ) [NeZero n] :
    let C := (P.adicFiltration O J (n+k)).step (-((n+k:ℕ):ℝ)+n)
    let X := (L.reduction (n+k)).app (U.infKer (p.mapAlgebraMap K))
    let Y := ((L.reduction (n+k)).app U).infKer p
    ((n+k:ℕ):ℝ) * dist (X ⊔ C) (Y ⊔ C) =
      L.truncatedIndex p U (n+k) - L.truncatedIndex p U k := by
  intro C X Y
  have e : dist (X ⊔ C).1 (Y ⊔ C).1 = ((n+k:ℕ):ℝ) * dist (X ⊔ C) (Y ⊔ C) :=
    Subquotient.dist_coe _ _
  have b : C.1 = P.ball n J := layer_step (Nat.le_add_right n k)
  have a : X.1 ⊔ P.ball n J = L.lattice (U.infKer (p.mapAlgebraMap K)) n :=
    (L.isRay _).sup_ball (Nat.le_add_right n k)
  rw [← e,join_value,join_value,b,a]
  unfold Y
  rw [kernel_lattice,dist_of_le (L.lattice_infKer_le_sup_ball p U n k),
    L.truncatedIndex_add_sub]

theorem map_drop {D : RankModule K} (t : Matrix H J K) (Y Z : D.Sub J)
    (z : Z.map t = ⊥) : (Y ⊔ Z).map t = Y.map t := by
  rw [(Sub.gc_map_comap t).l_sup,z,sup_bot_eq]

end HeightGeometry.Tower
