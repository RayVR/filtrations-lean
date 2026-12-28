import CutMatrix

/-!
# Elimination in a rank module

An invertible block on free coordinates contributes its size to the rank.
The Schur complement acts on the other coordinates.
-/

noncomputable section
open ValuedModule RankModule Matrix MetricLattice
namespace HeightGeometry.Tower

variable {O I J K : Type} [CommRing O] {M : RankModule O}
  [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]

theorem eliminate_rows (U : M.Sub J) (a : Matrix I J O) (h : Matrix I K O)
    (c : Matrix K J O) (D E : Matrix K K O) (de : D * E = 1) (ed : E * D = 1) :
    dim ((U.directSum (⊤ : M.Sub K)).map ((a.fromCols h).fromRows (c.fromCols D))) =
      Fintype.card K + dim (U.map (a - h * E * c)) := by
  have e :
      (((U.directSum (⊤ : M.Sub K)).infKer (c.fromCols D)).map (a.fromCols h)) =
        U.map (a - h * E * c) := by
    apply Sub.ext
    intro y
    rw [Sub.mem_map,Sub.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [Sub.mem_infKer,Sub.mem_directSum,onTuples_fromCols] at hx
      refine ⟨_,hx.1.1,?_⟩
      have w := congrArg (onTuples E) (eq_neg_of_add_eq_zero_right hx.2)
      rw [← onTuples_mul,ed,onTuples_one,map_neg] at w
      rw [onTuples_fromCols,w,map_neg,map_sub,LinearMap.sub_apply,
        onTuples_mul,onTuples_mul,sub_eq_add_neg]
    · rintro ⟨x,hx,rfl⟩
      refine ⟨Sum.elim x (-(onTuples E (onTuples c x))),?_,?_⟩
      · rw [Sub.mem_infKer,Sub.mem_directSum,onTuples_fromCols]
        refine ⟨⟨hx,Sub.mem_top _⟩,?_⟩
        change onTuples c x + onTuples D (-(onTuples E (onTuples c x))) = 0
        rw [map_neg,← onTuples_mul,de,onTuples_one,add_neg_cancel]
      · rw [onTuples_fromCols,map_sub,LinearMap.sub_apply,onTuples_mul,onTuples_mul,
          sub_eq_add_neg]
        exact congrArg ((onTuples a x) + ·) (map_neg (onTuples h) _)
  rw [vertical_rank,e,map_sum,Sub.map_top_of_mul_eq_one de,sup_top_eq,dim_top]

end HeightGeometry.Tower
