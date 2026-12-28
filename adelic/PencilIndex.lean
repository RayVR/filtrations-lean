import LocalIntersection

/-!
# The local index of a primitive member of the pencil

The horizontal projection and the output on the fixed
relation suffice for all primitive pairs.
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
variable {A C D : M.Sub Unit} (h : IsCompl A D) (g : IsCompl A C)
  {p q u s : O}
local notation "B" => (pencilSource A C D)
local notation "Z" => (splitRelation A C D)
local notation "Hor" => (A ⊓ (C ⊔ D))
local notation "I" => (C ⊓ D)
local notation "ιf" => (algebraMap O F)
local notation "Y(" a "," b ")" => (pencilSpace A C D (ιf a) (ιf b))
local notation "Id" => (1 : Matrix Unit Unit O)
local notation "plus" => (Matrix.fromCols Id Id)

theorem pencil_reduction_inside (p q : O) (n : ℕ+) :
    (((L.reduction n).app B).map (pencilLift p q)) ≤ (L.reduction n).app Z := by
  refine le_trans (show _ ≤ (L.reduction n).app ((B).map ((pencilLift p q).mapAlgebraMap F)) from
    (L.reduction n).map_app_le (pencilLift p q) B) ?_
  rw [pencilLift_algebra]
  exact (L.reduction n).isLax.monotone (pencil_lift_le _ _)

theorem pencil_projection_index (n : ℕ+) :
    L.truncatedIndex (secondRow O) B n =
      (n : ℝ) * (dim Hor - dim (((L.reduction n).app B).map (secondRow O))) := by
  rw [row_index_eq,show (secondRow O).mapAlgebraMap F = secondRow F from by
    simp [secondRow,fromCols_map],pencil_projection]

include h g in
theorem pencil_sum_index (n : ℕ+) :
    L.truncatedIndex (sumRow O) Z n =
      (n : ℝ) * (dim Z - dim (((L.reduction n).app Z).map (sumRow O))) := by
  rw [row_index_eq,show (sumRow O).mapAlgebraMap F = sumRow F from by
    simp [sumRow,fromCols_map],splitRelation_injective h g le_rfl]

variable (projFin : L.HasFiniteIndex (secondRow O) (pencilSource A C D))
  (outFin : L.HasFiniteIndex (sumRow O) (splitRelation A C D))

include h g projFin outFin in
theorem pencil_single_index (primitive : IsCoprime p q) :
    L.HasFiniteIndex (pencilRow p q) B ∧ L.index (pencilRow p q) B ≤
      L.index (secondRow O) B + L.index (sumRow O) Z := by
  apply row_index_le
  intro n
  apply le_trans _ (add_le_add (le_ciSup projFin (n:ℕ)) (le_ciSup outFin (n:ℕ)))
  rw [row_index_eq,pencil_projection_index,pencil_sum_index L h g,← mul_add,pencilRow_algebra]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change dim (Y(p,q)) - _ ≤ _
  rw [pencil_rank h g (primitive.map ιf),← (pencil_dimensions h g).1]
  let π := L.reduction n
  have inside := pencil_reduction_inside (A := A) (C := C) (D := D) L p q n
  have red : π.app B = (π.app I).directSum (π.app (splitLift A D C)) :=
    π.isLax.map_directSum _ _
  rw [red] at inside
  have d := pencil_single_defect (H := π.app Hor) primitive inside
  rw [← red,π.dim_app,π.dim_app,π.dim_app] at d
  exact d

end JetGeometry
