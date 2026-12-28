import ScaleDefect

/-!
# The index stays bounded even at primes of the multiplier

The two fixed rows are addition on A ⊕ D and projection
onto D on the lift of C. Their indices bound the index
of (t,1) without a condition on the order of t.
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
  {A C D : M.Sub Unit} (h : IsCompl A D) (g : IsCompl A C)

local notation "W" => (splitLift A D C)
local notation "G" => (Sub.directSum A D)
local notation "p₀" => (scaleRow (0 : O))
local notation "p₁" => (scaleRow (1 : O))

theorem row_index_formula {U : M.Sub ι} (p : Matrix Unit ι O)
    (rank : dim (U.map (p.mapAlgebraMap F)) = dim U) (m : ℕ+) :
    L.truncatedIndex p U m = (m : ℝ) * (dim ((L.reduction m).app U) -
      dim (((L.reduction m).app U).map p)) := by
  have le : ((L.reduction m).app U).map p ≤ (L.reduction m).app (U.map (p.mapAlgebraMap F)) :=
    (L.reduction m).map_app_le p U
  have eq : (m : ℝ) * dist ((L.reduction m).app (U.map (p.mapAlgebraMap F)))
      (((L.reduction m).app U).map p) = L.truncatedIndex p U m :=
    L.mul_dist_map_eq_truncatedIndex (σ := .id O) m rfl p U
  rw [← eq,dist_comm,dist_of_le le]
  congr 2
  exact ((L.reduction m).dim_app _).trans (rank.trans ((L.reduction m).dim_app _).symm)

include h g in
theorem scaled_index (bottom : L.HasFiniteIndex p₀ W) (add : L.HasFiniteIndex p₁ G)
    (t : O) (pos : algebraMap O F t ≠ 0) :
    L.index (scaleRow t) W ≤ L.index p₀ W + L.index p₁ G := by
  have full : dim ((G).map ((p₁).mapAlgebraMap F)) = dim G := by
    rw [scaleRow_algebra,map_one,← splitLift_top,splitLift_add h,splitLift_rank h]
  have second : dim ((W).map ((p₀).mapAlgebraMap F)) = dim W := by
    rw [scaleRow_algebra,_root_.map_zero,lift_second_rank g]
  have moved : dim ((W).map ((scaleRow t).mapAlgebraMap F)) = dim W := by
    rw [scaleRow_algebra,splitLift_scaled h pos,Reduction.dim_app,splitLift_rank h]
  refine ciSup_le (fun n => ?_)
  let m : ℕ+ := ⟨n+1,Nat.succ_pos _⟩
  apply (L.truncatedIndex_mono (scaleRow t) W (show n ≤ m from Nat.le_succ _)).trans
  apply le_trans _ (add_le_add (le_ciSup bottom (m : ℕ)) (le_ciSup add (m : ℕ)))
  change L.truncatedIndex (scaleRow t) W m ≤
    L.truncatedIndex p₀ W m + L.truncatedIndex p₁ G m
  rw [row_index_formula L _ moved m,row_index_formula L _ second m,
    row_index_formula L _ full m,← mul_add]
  have inside : (L.reduction m).app W ≤ (L.reduction m).app G :=
    (L.reduction m).isLax.monotone ((splitLift_mono le_top).trans_eq splitLift_top)
  rw [(L.reduction m).isLax.map_directSum] at inside ⊢
  exact mul_le_mul_of_nonneg_left (scaled_row_defect inside t) (by positivity)

end JetGeometry
