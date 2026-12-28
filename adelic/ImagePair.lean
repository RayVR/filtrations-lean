import New.Foundations.Place.Pairing

/-!
# A local lower bound for the image of an integral row

Suppose an integral row sends the lattice into a specified
Rees lattice. The kernel can have positive rank.
The degree change on its image is at least minus the index.
-/

noncomputable section
open RankModule ValuedModule RealFiltration Matrix
  PlaceModule PlaceModule.IntegralStructure MetricLattice CompleteMetricLattice
  CatZeroCone FiltrationPairing Filter Topology
open scoped RealInnerProductSpace NNReal
namespace JetGeometry

variable {O F R : Type} [CommRing O] [CommRing F] [Algebra O F] [CommRing R] [Algebra O R]
  {M : RankModule F} {P : PlaceModule R} (L : P.IntegralStructure O M)
  {ι : Type} [Fintype ι]

theorem image_pair {W : M.Sub ι} {q : Matrix Unit ι O} {z : M.Filtration}
    (finite : L.HasFiniteIndex q W) (moves : q ∈ L.reesHom W 0 z) :
    0 ≤ L.pairing.pair (indicator (W.map (q.mapAlgebraMap F))) z + L.index q W := by
  refine ge_of_tendsto' (L.tendsto_pair_indicator_add_index finite z) (fun n => ?_)
  let T := (L.reduction n).app W
  let Ξ := P.adicFiltration O ι n
  let Y := L.reesFiltration z n
  have steps (a) : q ∈ (T ⊓ Ξ.step a).hom (Y.step a) := by
    refine Sub.mem_hom.mpr (fun v hv => ?_)
    obtain ⟨left,right⟩ := Sub.mem_inf.mp hv
    have src : L.reesFiltration ((0 : M.Filtration).pow ι) n = Ξ := by
      have zero : (0 : M.Filtration).pow ι = 0 := Filtration.pi_zero _
      rw [zero,reesFiltration,RealFiltration.map_zero,coneAdd_zero]
    have dest := L.mem_reesHom.mp moves n a v left (src.symm ▸ right)
    rwa [Filtration.pow_unit] at dest
  have bound := inner_indicator_supermodular steps ⊥
  let K := W.infKer (q.mapAlgebraMap F)
  have neg : ⟪indicator (T.infComap q ⊥),Ξ⟫ ≤ ⟪indicator ((L.reduction n).app K),Ξ⟫ :=
    antitone_inner_indicator_adicFiltration ((L.reduction n).app_infKer_le q W)
  have avg (U : M.Sub ι) : ⟪indicator ((L.reduction n).app U),Ξ⟫ = meanAdicJump n * dim U := by
    simpa only [RealFiltration.map_indicator,mean_indicator] using!
      L.inner_map_adicFiltration n (indicator U)
  rw [inner_indicator_bot,add_zero,avg] at bound
  rw [avg] at neg
  have rank : dim (W.map (q.mapAlgebraMap F)) + dim K = dim W :=
    dim_map_add_dim_infKer _ _
  rw [sub_nonneg]
  rw [← rank,mul_add,Sub.mapSup_eq,sup_bot_eq] at bound
  linarith only [bound,neg]

end JetGeometry
