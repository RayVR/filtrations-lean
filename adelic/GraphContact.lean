import GraphReduction

/-!
# Recovery of every truncated matrix index

Test a subspace on the first axis against the graph of
the negative matrix. Subtract the generic intersection.
The result is exactly the index at the chosen depth.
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

def excess (S T : M.Sub I) (n : ℕ) : ℝ :=
  L.pairing.pair (RealFiltration.indicator S) ((n:ℝ≥0) • RealFiltration.indicator T) -
    n * dim (S ⊓ T)

theorem excess_eq (S T : M.Sub I) (n : ℕ) [NeZero n] :
    excess L S T n = n * (dim ((L.reduction n).app S ⊓ (L.reduction n).app T) -
      dim (S ⊓ T)) := by
  rw [excess,contact,mul_sub]

theorem excess_comm (S T : M.Sub I) (n : ℕ) [NeZero n] :
    excess L S T n = excess L T S n := by
  rw [excess_eq,excess_eq,inf_comm S,inf_comm ((L.reduction n).app S)]

variable [DecidableEq J]

theorem graph_index (p : Matrix J I O) (S : M.Sub I) (n : ℕ) [NeZero n] :
    excess L (S.directSum (⊥ : M.Sub J))
      ((⊤ : M.Sub (I ⊕ J)).infKer ((p.mapAlgebraMap K).fromCols 1)) n =
    L.truncatedIndex p S n := by
  let D := S.directSum (⊥ : M.Sub J)
  let r := L.reduction n
  have a := dim_map_add_dim_infKer ((p.mapAlgebraMap K).fromCols 1) D
  have b := dim_map_add_dim_infKer (p.fromCols 1) (r.app D)
  have e : r.app D = (r.app S).directSum (⊥ : (P.adicQuotient O n).Sub J) := by
    exact (r.isLax.map_directSum S ⊥).trans (by rw [Reduction.app_bot])
  rw [r.dim_app,e,joined_image] at b
  rw [show D = S.directSum (⊥ : M.Sub J) from rfl,joined_image] at a
  simp only [D,r] at e a b
  rw [excess_eq,reduction_graph,e,meet_kernel,meet_kernel,length_image]
  apply congrArg ((n:ℝ) * ·)
  linarith only [a,b]

end HeightGeometry.Tower
