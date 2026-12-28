import AdicFlag

/-!
# A row of small index on a reduced subspace

The rank defect of a row on the whole source bounds
its defect on every subspace. An index bound at depth n
therefore controls the integral on each indicator.
-/

noncomputable section
open RankModule ValuedModule Matrix RealFiltration PlaceModule
  MetricLattice CatZeroCone Filter Topology
open scoped RealInnerProductSpace NNReal
namespace JetGeometry

variable {O R : Type} [CommRing O] [CommRing R] [Algebra O R] {P : PlaceModule R}
  {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]



variable {G : (P.adicQuotient O n).Sub ι} {U : Type*} [CompleteMetricLattice U]
  (ρ : MetricLatticeHom U (Set.Iic G)) (σ : MetricLatticeHom U ((P.adicQuotient O n).Sub Unit))
  (p : Matrix Unit ι O)

theorem row_defect {V : RankModule O} {B C : V.Sub ι} (le : B ≤ C) :
    dim B - dim (B.map p) ≤ dim C - dim (C.map p) := by
  have inc : B.infKer p ≤ C.infKer p := Sub.infComap_mono le le_rfl
  linarith only [dim_mono inc,dim_map_add_dim_infKer p B,dim_map_add_dim_infKer p C]

theorem adic_projection {K : ℝ} (index : (n : ℝ) * (val G - val (G.map p)) ≤ K)
    (steps : ∀ S : U, (ρ S).val.map p ≤ σ S)
    (avg : ((P.adicFiltration O ι n).restrict G).mean = (P.adicFiltration O Unit n).mean)
    (x : RealFiltration U) (b : x.IsBounded n) (S : U) :
    |⟪indicator (ρ S),(P.adicFiltration O ι n).restrict G ∔ x.map ρ⟫ -
      ⟪indicator (σ S),P.adicFiltration O Unit n ∔ x.map σ⟫| ≤ 4 * K := by
  let f (V : Set.Iic G) := V.val.map p
  have sup (V W : Set.Iic G) : f (V ⊔ W) = f V ⊔ f W :=
    (Sub.gc_map_comap p).l_sup
  have loss (V : Set.Iic G) : val V - val (f V) ≤ val G - val (G.map p) :=
    row_defect p V.2
  have ranks : val (⊤ : Set.Iic G) = val (⊤ : (P.adicQuotient O n).Sub Unit) := by
    rw [← ρ.map_top',← σ.map_top',ρ.val_map,σ.val_map]
  have means : ((P.adicFiltration O ι n).restrict G ∔ x.map ρ).mean =
      (P.adicFiltration O Unit n ∔ x.map σ).mean := by
    rw [mean_coneAdd,mean_coneAdd,mean_map,mean_map,avg]
  have moves (a) : f (((P.adicFiltration O ι n).restrict G ∔ x.map ρ).step a) ≤
      (P.adicFiltration O Unit n ∔ x.map σ).step a :=
    map_step_coneAdd_le sup (adic_step_row n p G) (fun r => steps (x.step r)) a
  have small := projection_loss (by positivity)
    (bound_sum (bound_restriction G (adic_bounded n)) (bound_image ρ b))
    (bound_sum (adic_bounded n) (bound_image σ b)) ranks means f
    (fun _ _ le => Sub.map_mono p le) loss moves
    ((ρ.val_map S).trans (σ.val_map S).symm) (steps S) sup
  exact small.trans (by linarith only [index])

end JetGeometry
