import ClosedGraph
import FibreEmbedding
import ReductionMetric

/-!
# Generic reduction on the closed cone of bundle filtrations

For integral marks take the reductions of the weights and mark
them at the reduced points. Take the whole bundle filtration in
the unit of each stage. These pairs form a dense part of the
graph of a unique cone embedding.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration CatZeroCone CatZeroCone.Ultralimit
open RankModule Filter Topology FiltrationCone
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] (A : FiltrationCone F)


/-- A point of the relation consists of a nonnegative multiple
of a marked filtration and its proposed image. Neither the weights
nor their representatives need to be canonical. -/
def reductionPairs : Set (LimitBundleFiltration A × Ultralimit (stageUltrafilter F)
    (fun q => LimitBundleFiltration (A.fibre q.2.ideal).M.Filtration)) :=
  {p | ∃ (I : Type) (_ : Fintype I) (ν : I ↪ OnePoint F) (a : I → OnePoint (𝓞 F))
    (ρ : ∀ q : Stage F, I ↪ OnePoint 𝔽̄_[q.2.p]) (x : I → A) (z : I → A.FiltrationsModP)
    (c : ℝ≥0), (∀ i, ν i = (a i).map (algebraMap _ F)) ∧
    (∀ᶠ q in stageUltrafilter F, ∀ i, ρ q i = (a i).map q.2.toResidue) ∧
    (∀ i, Represents (z i) (A.reduce (x i))) ∧
    p = (c • hnFiltration ν x,c • hnReduction A ρ z)}

/-- In particular the closure is stable under the addition law
of the ambient bundle cone. -/
theorem adelic_subcone : IsSubcone (hnClosure A) := by
  apply hn_isSubcone
  intro I _ ν z s off t le
  exact adelic_full_contact z off le

/-- The approximants can avoid any prescribed point, including
a point in a given presentation of the target. -/
theorem approximate_away {Ω : LimitBundleFiltration A} (member : Ω ∈ hnClosure A)
    (p : OnePoint F) {ε : ℝ} (pos : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (ν : I ↪ OnePoint F) (a : I → OnePoint (𝓞 F))
      (x : I → A) (c : ℝ≥0), (∀ i, ν i = (a i).map (algebraMap _ F)) ∧
      p ∉ Set.range ν ∧ dist Ω (c • hnFiltration ν x) < ε := by
  let s : ℕ ↪ OnePoint F := ⟨fun n => (n : F),
    OnePoint.coe_injective.comp Nat.cast_injective⟩
  obtain ⟨u,avoid⟩ := Filter.Eventually.exists_embedding
    (s.injective.tendsto_cofinite.eventually (eventually_cofinite_ne p))
  have lim := (sparse_reconstruction (X := A) (by
    intro I _ ν z s off t le
    exact adelic_full_contact z off le) (u.trans s)).mp member
  obtain ⟨n,near⟩ := (Metric.tendsto_nhds.mp lim ε pos).exists
  let J := Fin ((n+1)^2)
  let ν : J ↪ OnePoint F := Fin.valEmbedding.trans (u.trans s)
  let a := fun i : J => ((u i.val : 𝓞 F) : OnePoint (𝓞 F))
  let t := ((n+1 : ℕ) : ℝ≥0)⁻¹
  let x := fun j => t • Ω.fibre (ν j)
  let c := ((Fintype.card J : ℝ≥0) * t)⁻¹
  refine ⟨J,inferInstance,ν,a,x,c,?_,?_,by rw [dist_comm]; exact near⟩
  · intro i
    change ((u i.val : F) : OnePoint F) = ((algebraMap (𝓞 F) F (u i.val : 𝓞 F)) : OnePoint F)
    rw [map_natCast]
  · exact fun ⟨i,eq⟩ => avoid i.val eq

/-- The projective line over the number field allows arbitrary
marks. Even nonnegative integer marks suffice for density. -/
theorem integral_density : closure (Prod.fst '' reductionPairs A) = hnClosure A := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (adelic_subcone A).isClosed
    rintro _ ⟨_,⟨I,fin,ν,a,ρ,x,z,c,_,_,_,rfl⟩,rfl⟩
    exact subset_closure ⟨I,fin,ν,x,c,rfl⟩
  intro Ω member
  apply Metric.mem_closure_iff.mpr
  intro ε pos
  obtain ⟨J,fin,ν,a,x,c,integral,_,near⟩ := approximate_away A member .infty pos
  obtain ⟨ρ,nodes⟩ := exists_reduced_markedPoints integral
  let z := fun j => (A.reduce (x j)).out
  exact ⟨_,⟨_,⟨J,fin,ν,a,ρ,x,z,c,integral,nodes,
    fun i => (A.reduce (x i)).represents_out,rfl⟩,rfl⟩,near⟩

/-- A single isometric reduction preserves the metric, pairings,
scaling and addition. Its graph is precisely the closure of the
pairs from all integral presentations. -/
theorem bundle_embedding :
    letI := (adelic_subcone A).catZeroCone
    let Y := Ultralimit (stageUltrafilter F)
      (fun q => LimitBundleFiltration (A.fibre q.2.ideal).M.Filtration)
    ∃! f : hnClosure A → Y, IsConeEmbedding f ∧
      ∀ (x : hnClosure A) (y : Y), (x.val,y) ∈ closure (reductionPairs A) ↔ f x = y := by
  refine embedding_of_pairs (adelic_subcone A) (reductionPairs A) (integral_density A).ge ?_
  rintro _ ⟨I,fin,ν,a,ρ,x,z,c,marks,nodes,rep,rfl⟩ _
    ⟨L,fin',μ,b,σ,y,w,r,marks',nodes',rep',rfl⟩
  exact reduction_inner marks marks' nodes nodes' rep rep' c r

end JetGeometry
