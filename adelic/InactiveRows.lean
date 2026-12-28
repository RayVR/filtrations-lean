import SparseCut

/-!
# Elimination when the extra variables vanish

On x,y,z with y zero, the middle output already gives x.
The extra rows then give no new rank.
-/

noncomputable section
open ValuedModule RankModule Matrix MetricLattice
namespace HeightGeometry.Tower

variable {O I J K : Type} [CommRing O] {M : RankModule O}
  [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
  [DecidableEq I] [DecidableEq J]
  (h : Matrix I K O) (c : Matrix K J O) (D E : Matrix K K O)
local notation "a₀" => (cutMatrix (0 : Matrix I J O))
local notation "h₀" => (Matrix.fromRows h (0 : Matrix J K O))
local notation "c₀" => (Matrix.fromCols (Matrix.fromCols c (0 : Matrix K J O)) (0 : Matrix K I O))

omit [DecidableEq K] in
theorem sparseCut_bot (p : Matrix I J O) (U : M.Sub J) (T : M.Sub I) :
    dim ((((U.directSum ⊥).directSum T).directSum (⊥ : M.Sub K)).map (sparseCut h c D)) =
      dim (((U.directSum ⊥).directSum T).map (cutMatrix p)) := by
  have e : sparseCut h c D =
      (Matrix.fromRows a₀ c₀).fromCols (Matrix.fromRows h₀ D) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [e,map_sum,Sub.map_bot,sup_bot_eq]
  let X := (U.directSum (⊥ : M.Sub J)).directSum T
  have k : X.infKer (Matrix.fromRows a₀ c₀) = X.infKer a₀ := by
    rw [Sub.infKer_fromRows]
    apply Sub.ext
    intro z
    rw [Sub.mem_infKer]
    refine and_iff_left_of_imp fun hz => ?_
    unfold X cutMatrix at hz
    rw [Sub.infKer_fromRows,Sub.mem_infKer,Sub.mem_infKer,Sub.mem_directSum,
      Sub.mem_directSum,Sub.mem_bot] at hz
    have u := hz.2
    rw [onTuples_fromCols,onTuples_fromCols,hz.1.1.1.2,onTuples_one,
      onTuples_one,map_zero,LinearMap.zero_apply,add_zero,add_zero] at u
    rw [onTuples_fromCols,onTuples_fromCols,u,map_zero,map_zero,map_zero,
      LinearMap.zero_apply,LinearMap.zero_apply,add_zero,add_zero]
  have a := dim_map_add_dim_infKer (Matrix.fromRows a₀ c₀) X
  rw [k] at a
  have b := dim_map_add_dim_infKer a₀ X
  have r := add_right_cancel (a.trans b.symm)
  rw [r,cutMatrix_dim,cutMatrix_dim,inf_bot_eq,Sub.map_bot,Sub.map_bot]

end HeightGeometry.Tower
