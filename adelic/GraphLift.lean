import ShearIndex
import AdicProjection

/-!
# A common copy of a flag inside a graph

The first row identifies the graph with the ambient space.
Intersect the graph with the inverse image of each step.
Both projection costs can then be measured against one
flag in the reduced graph.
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

variable {V : M.Sub ι} {p : Matrix Unit ι F} (rank : dim V = 1)
  (onto : V.map p = ⊤) (f : M.Hom M)

include rank onto in
theorem graph_lift_rank (T : M.Sub Unit) :
    dim (V.infComap p T) = dim T := by
  have le := val_mapSup_add_val_infComap V p T
  rw [Sub.mapSup_eq,onto,top_sup_eq] at le
  have one : val (⊤ : M.Sub Unit) = 1 := by simp
  linarith only [le,one,rank]

include onto in
theorem graph_lift_first (T : M.Sub Unit) : (V.infComap p T).map p = T := by
  refine Sub.ext fun x => ?_
  constructor
  · intro hx
    obtain ⟨u,mem,rfl⟩ := Sub.mem_map.mp hx
    exact (Sub.mem_infComap.mp mem).2
  intro hx
  have all : x ∈ V.map p := by rw [onto]; simp
  obtain ⟨u,mem,rfl⟩ := Sub.mem_map.mp all
  exact Sub.mem_map.mpr ⟨_,Sub.mem_infComap.mpr ⟨mem,hx⟩,rfl⟩

variable (n : ℕ) [NeZero n]
local notation "red" => (PlaceModule.IntegralStructure.reduction L n)
local notation "G" => (Reduction.app red V)
local notation "lift" => (fun U : M.Sub Unit => V.infComap p (f.app U))

def graphLift : MetricLatticeHom (M.Sub Unit) (Set.Iic G) where
  toFun S := ⟨(red).app (lift S),(red).isLax.monotone (Sub.infComap_le_left ..)⟩
  monotone' _ _ le := (red).isLax.monotone
    (Sub.infComap_mono le_rfl (f.isLax.monotone le))
  map_top' := by
    apply Subtype.ext
    apply congrArg (red).app
    change V.infComap p (f.app ⊤) = V
    rw [Reduction.app_top]
    exact Sub.ext fun x => by simp [Sub.mem_infComap]
  val_map S := ((red).dim_app _).trans
    ((graph_lift_rank rank onto _).trans (f.dim_app S))

local notation "adic" => (PlaceModule.adicFiltration O ι P n)
local notation "Ξ" => (PlaceModule.adicFiltration O Unit P n)
local notation "ρ" => (graphLift L rank onto f n)

include rank onto in
theorem graph_row (q : Matrix Unit ι O) (finite : L.HasFiniteIndex q V)
    {E : ℝ} (price : L.index q V ≤ E) (full : V.map (q.mapAlgebraMap F) = ⊤)
    (u : M.Hom M) (image : ∀ S : M.Sub Unit, (lift S).map (q.mapAlgebraMap F) = u.app S)
    (S : M.Sub Unit) (x : M.Filtration) (b : x.IsBounded n) :
    |⟪indicator (ρ S),(adic).restrict G ∔ x.map ρ⟫ -
      ⟪indicator ((red).app (u.app S)),L.reesFiltration (x.map u.subspaceHom) n⟫| ≤ 4 * E := by
  let σ : MetricLatticeHom (M.Sub Unit) ((P.adicQuotient O n).Sub Unit) :=
    { toFun := fun T => (red).app (u.app T)
      monotone' := fun _ _ le => (red).isLax.monotone (u.isLax.monotone le)
      map_top' := by rw [Reduction.app_top,Reduction.app_top]
      val_map := fun T => ((red).dim_app _).trans (u.dim_app T) }
  have steps (T : M.Sub Unit) : (ρ T).val.map q ≤ σ T := by
    have bound := (red).map_app_le q (lift T)
    rw [image] at bound
    exact bound
  have avg : ((adic).restrict G).mean = (Ξ).mean := by
    rw [adic_mean,adic_unit_mean L n,rank,mul_one]
  have bd : (n : ℝ) * (val G - val ((G).map q)) ≤ E := by
    have eq := (L.mul_dist_le_index finite ⟨n,NeZero.pos _⟩).trans price
    rw [full,Reduction.app_top,dist_comm,dist_of_le le_top] at eq
    have dimEq : val G = val (⊤ : (P.adicQuotient O n).Sub Unit) := by
      change dim G = dim _
      rw [Reduction.dim_app,rank,dim_top,Fintype.card_unit,Nat.cast_one]
    rwa [dimEq]
  exact adic_projection ρ σ q bd steps avg x b S

end JetGeometry
