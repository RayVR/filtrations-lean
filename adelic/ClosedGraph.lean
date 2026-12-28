import HNConvex

/-!
# From a relation to a cone embedding

If a relation preserves all mutual inner products, the distance
of any two pairs is already their distance in the first factor.
Closing the relation therefore gives one value over each point
in the closure of its domain.
-/

noncomputable section
open CatZeroCone Set
open scoped RealInnerProductSpace

namespace JetGeometry

/-- No function on the initial presentations needs to be chosen.
The relation may list the same point in different ways. -/
theorem embedding_of_pairs {X Y : Type*} [CatZeroCone X] [CatZeroCone Y]
    {C : Set X} (cone : IsSubcone C) (R : Set (X × Y))
    (dense : C ⊆ closure (Prod.fst '' R))
    (same : ∀ p ∈ R, ∀ q ∈ R, ⟪p.2,q.2⟫ = ⟪p.1,q.1⟫) :
    letI := cone.catZeroCone
    ∃! f : C → Y, IsConeEmbedding f ∧
      ∀ (x : C) (y : Y), (x.val,y) ∈ closure R ↔ f x = y := by
  let inst := cone.catZeroCone
  have closed (p) (hp : p ∈ closure R) (q) (hq : q ∈ closure R) :
      ⟪p.2,q.2⟫ = ⟪p.1,q.1⟫ := by
    apply sub_eq_zero.mp
    refine (isClosed_singleton (x := (0 : ℝ))).closure_subset
      (map_mem_closure₂ (f := fun p q : X × Y => ⟪p.2,q.2⟫ - ⟪p.1,q.1⟫)
        (by fun_prop) hp hq ?_)
    exact fun u hu v hv => sub_eq_zero.mpr (same u hu v hv)
  have metric (p) (hp : p ∈ closure R) (q) (hq : q ∈ closure R) :
      dist p.2 q.2 = dist p.1 q.1 := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,dist_sq_eq,dist_sq_eq,
      ← inner_self,← inner_self,← inner_self,← inner_self,
      closed p hp p hp,closed q hq q hq,closed p hp q hq]
  let π := fun p : closure R => p.val.1
  have iso : Isometry π := Isometry.of_dist_eq fun p q => by
    change dist p.val.1 q.val.1 = dist p.val q.val
    rw [Prod.dist_eq,metric p.val p.property q.val q.property,max_self]
  have complete : CompleteSpace ↥(closure R) := isClosed_closure.completeSpace_coe
  have onto : C ⊆ range π :=
    dense.trans (closure_minimal (by
      rintro _ ⟨p,hp,rfl⟩
      exact ⟨⟨p,subset_closure hp⟩,rfl⟩) iso.isClosedEmbedding.isClosed_range)
  have lift (x : C) : ∃ y : Y, (x.val,y) ∈ closure R := by
    obtain ⟨p,eq⟩ := onto x.property
    exact ⟨p.val.2,eq ▸ (show (π p,p.val.2) ∈ closure R from p.property)⟩
  choose f graph using lift
  have unique (x : C) (y : Y) : (x.val,y) ∈ closure R ↔ f x = y := by
    refine ⟨fun hy => dist_eq_zero.mp ?_,fun eq => eq ▸ graph x⟩
    exact (metric _ (graph x) _ hy).trans (dist_self _)
  refine ⟨f,⟨⟨fun x y => closed _ (graph x) _ (graph y)⟩,unique⟩,?_⟩
  intro g hg
  exact funext fun x => (hg.2 x (f x)).mp (graph x)

end JetGeometry
