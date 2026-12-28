import LocalIntersection
import Bridge

/-!
# Addition on two subspaces with fixed supports

At each finite depth the index of addition measures the
extra intersection after reduction. Thus the local pairing
of indicators equals the intersection rank in one quotient
times the depth.
-/

noncomputable section
open RankModule ValuedModule RealFiltration Matrix
  PlaceModule PlaceModule.IntegralStructure MetricLattice CompleteMetricLattice
  CatZeroCone FiltrationPairing Filter Topology
open scoped RealInnerProductSpace NNReal
namespace JetGeometry

variable {O F R : Type} [CommRing O] [Field F] [Algebra O F] [CommRing R] [Algebra O R]
  {M : RankModule F} {P : PlaceModule R} (L : P.IntegralStructure O M)
  {ι : Type} [Fintype ι]

local notation "Id" => (1 : Matrix Unit Unit O)

local notation "plus" => (Matrix.fromCols Id Id)

theorem truncated_sum (S T : M.Sub Unit) (n : ℕ+) :
    L.truncatedIndex plus (S.directSum T) n =
      (n:ℝ) * (dim ((L.reduction n).app S ⊓ (L.reduction n).app T) - dim (S ⊓ T)) := by
  let π := L.reduction n
  rw [row_index_eq,π.isLax.map_directSum,add_row_image]
  simp [fromCols_map,add_row_image]
  have a := val_sup_add_val_inf S T
  have b := val_sup_add_val_inf (π.app S) (π.app T)
  linarith only [a,b,π.dim_app S,π.dim_app T]

theorem pair_reduced (S T : M.Sub Unit) (n : ℕ+) :
    L.pairing.pair (indicator S) ((n:ℝ≥0) • indicator T) =
      (n:ℝ) * dim ((L.reduction n).app S ⊓ (L.reduction n).app T) := by
  have eq := Multiplicity.pair_index L S T (n:ℕ)
  rw [truncated_sum,CatZeroCone.inner_smul_right,inner_indicator_indicator,
    NNReal.coe_natCast] at eq
  linarith only [eq]

end JetGeometry
