import PencilDefect

/-!
# Integral rows with a section

A section over the coefficient ring gives a section after
each reduction. The local index then vanishes. This applies
to the projection from the kernel of addition.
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

variable (t : Matrix Unit ι O) (W : M.Sub ι)
local notation "Id" => (1 : Matrix Unit Unit O)

theorem row_index_eq (n : ℕ+) :
    L.truncatedIndex t W n = (n : ℝ) *
      (dim (W.map (t.mapAlgebraMap F)) - dim (((L.reduction n).app W).map t)) := by
  have le : ((L.reduction n).app W).map t ≤ (L.reduction n).app (W.map (t.mapAlgebraMap F)) :=
    (L.reduction n).map_app_le t W
  have e : (n : ℝ) * dist ((L.reduction n).app (W.map (t.mapAlgebraMap F)))
      (((L.reduction n).app W).map t) = L.truncatedIndex t W n :=
    L.mul_dist_map_eq_truncatedIndex (σ := .id O) n rfl t W
  rw [← e,dist_comm,dist_of_le le]
  congr 2
  exact (L.reduction n).dim_app _

theorem row_index_le {B : ℝ} (bound : ∀ n : ℕ+, L.truncatedIndex t W n ≤ B) :
    L.HasFiniteIndex t W ∧ L.index t W ≤ B := by
  have ub (n : ℕ) : L.truncatedIndex t W n ≤ B :=
    (L.truncatedIndex_mono t W (Nat.le_succ n)).trans (bound ⟨n+1,Nat.succ_pos _⟩)
  exact ⟨⟨B,Set.forall_mem_range.mpr ub⟩,ciSup_le ub⟩

theorem section_index (s : Matrix ι Unit O) (inv : t * s = Id)
    (section_le : (W.map (t.mapAlgebraMap F)).map (s.mapAlgebraMap F) ≤ W) :
    L.HasFiniteIndex t W ∧ L.index t W = 0 := by
  have bd : L.HasFiniteIndex t W ∧ L.index t W ≤ 0 := by
    apply row_index_le
    intro n
    let π := L.reduction n
    let Y := W.map (t.mapAlgebraMap F)
    have le : (π.app Y).map s ≤ π.app W :=
      (show (π.app Y).map s ≤ π.app (Y.map (s.mapAlgebraMap F)) from
        π.map_app_le s Y).trans (π.isLax.monotone section_le)
    have low := Sub.map_mono t le
    rw [Sub.map_map,inv,Sub.map_one] at low
    rw [row_index_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr ((π.dim_app Y).symm.trans_le (dim_mono low)))
  exact ⟨bd.1,le_antisymm bd.2 ((L.truncatedIndex_nonneg t W 0).trans (le_ciSup bd.1 0))⟩

theorem add_row_image {K : Type} [CommRing K] {N : RankModule K} (S T : N.Sub Unit) :
    (S.directSum T).map ((1 : Matrix Unit Unit K).fromCols 1) = S ⊔ T := by
  simpa [Sub.mapSup_eq] using Sub.map_directSum_mul_fromCols S 1
    (1 : Matrix Unit Unit K) T 1

theorem add_row_kernel {K : Type} [CommRing K] {N : RankModule K} (S T : N.Sub Unit) :
    ((S.directSum T).infKer ((1 : Matrix Unit Unit K).fromCols 1)).map
      ((1 : Matrix Unit Unit K).fromCols 0) = S ⊓ T := by
  simpa [Sub.infComap_one] using Sub.map_infKer_directSum S 1
    (1 : Matrix Unit Unit K) T 1

theorem add_kernel_index (S T : M.Sub Unit) :
    let W := (S.directSum T).infKer (((Id).fromCols Id).mapAlgebraMap F)
    L.HasFiniteIndex ((Id).fromCols (0 : Matrix Unit Unit O)) W ∧
      L.index ((Id).fromCols (0 : Matrix Unit Unit O)) W = 0 := by
  intro W
  apply section_index L _ _ ((Id).fromRows (-Id))
  · simp [fromCols_mul_fromRows]
  unfold W
  simp [fromCols_map,fromRows_map,add_row_kernel]
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Sub.mem_map.mp hy
  obtain ⟨a,b⟩ := Sub.mem_inf.mp hx
  rw [show (-Id).map (algebraMap O F) = -(1 : Matrix Unit Unit F) by ext; simp]
  apply Sub.mem_infKer.mpr
  rw [onTuples_fromRows,onTuples_one,map_neg,LinearMap.neg_apply,onTuples_one]
  refine ⟨Sub.mem_directSum.mpr ⟨a,neg_mem b⟩,?_⟩
  funext j
  simp [onTuples_fromCols,Function.comp_def]

end JetGeometry
