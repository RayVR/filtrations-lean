import RowSection
import DivisorCeiling

/-!
# The index of addition bounds local contact

Apply the local degree inequality to two identity rows.
The projection from the kernel has an integral section.
Only the index of addition remains.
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

theorem pair_union_bound (S T : M.Sub Unit) (z : M.Filtration)
    (finite : L.HasFiniteIndex ((Id).fromCols Id) (S.directSum T)) :
    L.pairing.pair (indicator S) z + L.pairing.pair (indicator T) z ≤
      L.pairing.pair (indicator (S ⊓ T)) z + L.pairing.pair (indicator (S ⊔ T)) z +
      L.index ((Id).fromCols Id) (S.directSum T) := by
  have id (V : M.Sub Unit) := section_index L Id V Id (one_mul _)
    (by simp)
  have ker := add_kernel_index L S T
  have sub := L.pair_indicator_add_index_le (t := Id) (x := z) (z := z)
    L.mem_reesHom_self (id S).1 (id T).1
    (by rw [one_mul]; exact ker.1) (by rw [one_mul]; exact finite)
  dsimp only at ker sub
  rw [one_mul,(id S).2,(id T).2,ker.2] at sub
  simp [fromCols_map,add_row_kernel,add_row_image,Filtration.pow_unit] at sub
  linarith only [sub]

theorem pair_excess_le_add_index (S T : M.Sub Unit) (e : ℝ≥0)
    (finite : L.HasFiniteIndex ((Id).fromCols Id) (S.directSum T)) :
    L.pairing.pair (indicator S) (e • indicator T) ≤
      (e:ℝ) * dim (S ⊓ T) + L.index ((Id).fromCols Id) (S.directSum T) := by
  let z := e • indicator T
  have sub := pair_union_bound L S T z finite
  let Q : FiltrationPairing (M.Sub Unit) e := L.pairing.scale e zero_le_one (by simp)
  have val (V : M.Sub Unit) : Q.pair (indicator V) (indicator T) =
      L.pairing.pair (indicator V) z := by simp [Q,FiltrationPairing.scale,z]
  have lo : (e:ℝ) * dim T ≤ L.pairing.pair (indicator T) z := by
    rw [← val]
    simpa only [inner_indicator_indicator,inf_idem] using
      Q.inner_le (indicator T) (indicator T)
  have hi := indicator_right_bound Q (S ⊔ T) T
  have mid := indicator_left_bound Q (S ⊓ T) T
  rw [val] at hi mid
  change L.pairing.pair (indicator S) z ≤ _
  linarith only [lo,hi,mid,sub]

end JetGeometry
