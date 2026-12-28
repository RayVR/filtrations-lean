import GraphIndicator
import UnitPairing

/-!
# A bound independent of both the local order and the second flag

The two actions scale the same summand by the same factor
with different complements. Their difference on a pair
is controlled by the unpaid part of a fixed index.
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
local notation "W" => (shearSource A C D)
local notation "t₀" => (sumRow O)
local notation "id₁" => (1 : Matrix Unit Unit O)
local notation "pr₁" => (Matrix.fromCols id₁ (0 : Matrix Unit Unit O))
local notation "pr₂" => (Matrix.fromCols (0 : Matrix Unit Unit O) id₁)
local notation "G(" t ")" => (Sub.map (Matrix.fromRows (sumRow F) (shearRow t)) W)

variable (finite : L.HasFiniteIndex (sumRow O) (shearSource A C D))

include h g finite in
theorem shear_probe (t : O) (pos : 1 + algebraMap O F t ≠ 0) (n : ℕ)
    (deep : algebraMap O R t ∈ (P.ballInterval n).annihilator)
    (x y : M.Filtration) {R₀ : ℝ} (b : x.IsBounded R₀) (B : ℝ≥0) :
    let f := (splitScale g _ pos).subspaceHom (ι := Unit)
    let u := (splitScale h _ pos).subspaceHom (ι := Unit)
    |L.pairing.pair ((y.truncate B).map u) (x.map u) -
      L.pairing.pair ((y.truncate B).map f) (x.map f)| ≤
        2 * B * (8 * (L.index t₀ W - L.truncatedIndex t₀ W n)) := by
  intro f u
  have info := shear_graph h g (algebraMap O F t)
  obtain ⟨left,right⟩ := shear_tail L h g finite t n deep
  let V := G(algebraMap O F t)
  have eq1 : (pr₁).mapAlgebraMap F = (1 : Matrix Unit Unit F).fromCols
      (0 : Matrix Unit Unit F) := by simp [fromCols_map]
  have eq2 : (pr₂).mapAlgebraMap F = (0 : Matrix Unit Unit F).fromCols
      (1 : Matrix Unit Unit F) := by simp [fromCols_map]
  have l : V.map ((pr₁).mapAlgebraMap F) = ⊤ := eq1.symm ▸ info.2.1
  have r : V.map ((pr₂).mapAlgebraMap F) = ⊤ := eq2.symm ▸ info.2.2
  apply row_truncated_flag L.pairing f u x y B
  intro S
  refine graph_indicator L info.1 l r (splitScale g _ pos) (splitScale h _ pos) ?_ left right S x b
  intro T
  rw [eq1,eq2]
  exact shear_link h g _ pos T

end JetGeometry
