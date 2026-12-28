import GraphLift

/-!
# Comparison of two integral projections

The same graph represents two actions on the space of
flags. A bound for the two projection indices gives a
bound for the change of the local pairing on every step.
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
variable {V : M.Sub ι} {p q : Matrix Unit ι O} (rank : dim V = 1)
  (onto : V.map (p.mapAlgebraMap F) = ⊤)
  (full : V.map (q.mapAlgebraMap F) = ⊤)
  (f u : M.Hom M)
  (link : ∀ T : M.Sub Unit, u.app T ≤ (V.infComap (p.mapAlgebraMap F) (f.app T)).map
    (q.mapAlgebraMap F))
  {E : ℝ} (left : L.HasFiniteIndex p V ∧ L.index p V ≤ E)
  (right : L.HasFiniteIndex q V ∧ L.index q V ≤ E)
local notation "φ" => (Reduction.subspaceHom (ι := Unit) (Hom.toReduction f))
local notation "ψ" => (Reduction.subspaceHom (ι := Unit) (Hom.toReduction u))
local notation "β" => (PlaceModule.IntegralStructure.pairing (ι := Unit) L)

include rank onto link in
theorem graph_image (T : M.Sub Unit) :
    (V.infComap (p.mapAlgebraMap F) (f.app T)).map (q.mapAlgebraMap F) = u.app T := by
  let W := V.infComap (p.mapAlgebraMap F) (f.app T)
  have eq : dim W = dim T := (graph_lift_rank rank onto _).trans (f.dim_app T)
  have cap := dim_map_add_dim_infKer (q.mapAlgebraMap F) W
  exact (eq_of_le_of_val_le (link T)
    (by linarith only [eq,cap,u.dim_app T,val_nonneg (W.infKer (q.mapAlgebraMap F))])).symm

include rank onto full link left right in
theorem graph_indicator (S : M.Sub Unit) (x : M.Filtration) {B : ℝ} (b : x.IsBounded B) :
    |(β).pair (indicator (u.app S)) (x.map ψ) -
      (β).pair (indicator (f.app S)) (x.map φ)| ≤ 8 * E := by
  have lim (y z : M.Filtration) :=
    FiltrationPairing.tendsto_ofTower z y (fun n => (L.reduction n).subspaceHom)
      (fun n => P.adicFiltration O Unit n)
  refine le_of_tendsto
    (((lim (indicator (u.app S)) (x.map ψ)).sub (lim (indicator (f.app S)) (x.map φ))).abs) ?_
  have large : Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ)) (hyperfilter ℕ+) atTop :=
    tendsto_natCast_atTop_atTop.comp PNat.tendsto_hyperfilter_atTop
  filter_upwards [large.eventually (eventually_ge_atTop B)] with n hn
  let red := L.reduction n
  let ξ := P.adicFiltration O Unit n
  have same : ⟪(indicator (u.app S)).map red.subspaceHom,ξ⟫ =
      ⟪(indicator (f.app S)).map red.subspaceHom,ξ⟫ := by
    rw [L.inner_map_adicFiltration,L.inner_map_adicFiltration,mean_indicator,mean_indicator]
    exact congrArg (_ * ·) ((u.dim_app S).trans (f.dim_app S).symm)
  rw [same,sub_sub_sub_cancel_right,RealFiltration.map_indicator,RealFiltration.map_indicator]
  have low := graph_row L rank onto f n p left.1 left.2 onto f
    (fun _ => graph_lift_first onto _) S x (b.mono hn)
  have hi := graph_row L rank onto f n q right.1 right.2 full u
    (graph_image rank onto f u link) S x (b.mono hn)
  rw [abs_sub_comm] at hi
  refine (abs_sub_le _ _ _).trans ((add_le_add hi low).trans ?_)
  linarith

end JetGeometry
