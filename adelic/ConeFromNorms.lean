import CofiniteTransport

/-!
# The closed cone determined by marked norms

For each point in the first cone, there is exactly one point
in the second with the prescribed fibres. This correspondence
is an embedding of metric cones. No topology or algebra on
the map of weights is assumed.
-/

noncomputable section
open NumberField CatZeroCone ParabolicBundle LimitBundleFiltration FiltrationCone Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F E L : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Infinite L]
    {A : FiltrationCone F} {B : FiltrationCone E}
    {p : L ↪ OnePoint F} {q : L ↪ OnePoint E} {f : A → B}
    (same : ∀ {I : Type} [Fintype I] (e : I ↪ L) (z : I → A),
      ‖hnFiltration (e.trans q) (f ∘ z)‖^2 = ‖hnFiltration (e.trans p) z‖^2)

include same

/-- The index type need only be infinite. Neither set of
observed points needs to contain a projective frame specified
in advance. -/
theorem cone_from_norms :
    letI := (adelic_subcone A).catZeroCone
    ∃! g : hnClosure A → LimitBundleFiltration B, IsConeEmbedding g ∧
      ∀ (x : hnClosure A) (y : LimitBundleFiltration B),
        g x = y ↔ y ∈ hnClosure B ∧ ∀ i, y.fibre (q i) = f (x.val.fibre (p i)) := by
  let inst := (adelic_subcone A).catZeroCone
  let R : Set (LimitBundleFiltration A × LimitBundleFiltration B) :=
    {r | r.1 ∈ hnClosure A ∧ r.2 ∈ hnClosure B ∧ ∀ i, r.2.fibre (q i) = f (r.1.fibre (p i))}
  have closed : IsClosed R := by
    have iso := (weights_from_norms same).isometry.continuous
    change IsClosed (Prod.fst ⁻¹' hnClosure A ∩ (Prod.snd ⁻¹' hnClosure B ∩
      {r | ∀ i, r.2.fibre (q i) = f (r.1.fibre (p i))}))
    refine IsClosed.inter ((adelic_subcone A).isClosed.preimage continuous_fst)
      (IsClosed.inter ((adelic_subcone B).isClosed.preimage continuous_snd) ?_)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq ((continuous_fibre (q i)).comp continuous_snd)
      (iso.comp ((continuous_fibre (p i)).comp continuous_fst))
  have inner : ∀ u ∈ R, ∀ v ∈ R, ⟪u.2,v.2⟫ = ⟪u.1,v.1⟫ := by
    intro u hu v hv
    exact paired_inner same hu.1 hv.1 hu.2.1 hv.2.1 (Eventually.of_forall hu.2.2)
      (Eventually.of_forall hv.2.2)
  have dense : hnClosure A ⊆ closure (Prod.fst '' R) := by
    intro X member
    let u := Infinite.natEmbedding L
    have l := (sparse_reconstruction (by
      intro I _ ν z s off t le
      exact adelic_full_contact z off le) (u.trans p)).mp member
    refine isClosed_closure.mem_of_tendsto l (Eventually.of_forall fun n => subset_closure ?_)
    let J := Fin ((n+1)^2)
    let e : J ↪ L := Fin.valEmbedding.trans u
    let t := (↑(n+1 : ℕ) : ℝ≥0)⁻¹
    let c := ((Fintype.card J : ℝ≥0) * t)⁻¹
    let z := fun i => t • X.fibre (p (e i))
    let H := c • hnFiltration (e.trans p) z
    let G := c • hnFiltration (e.trans q) (f ∘ z)
    refine ⟨(H,G),⟨subset_closure ⟨J,inferInstance,_,_,c,rfl⟩,
      subset_closure ⟨J,inferInstance,_,_,c,rfl⟩,fun i => ?_⟩,rfl⟩
    change G.fibre _ = f (H.fibre _)
    unfold G H
    rw [fibre_smul,fibre_smul,marked_from_norms same,(weights_from_norms same).map_smul]
  obtain ⟨g,⟨iso,graph⟩,_⟩ := embedding_of_pairs (adelic_subcone A) R dense inner
  rw [closed.closure_eq] at graph
  have graph' (x : hnClosure A) (y : LimitBundleFiltration B) :
      g x = y ↔ y ∈ hnClosure B ∧ ∀ i, y.fibre (q i) = f (x.val.fibre (p i)) :=
    (graph x y).symm.trans ⟨fun h => h.2,fun h => ⟨x.property,h⟩⟩
  refine ⟨g,⟨iso,graph'⟩,fun k hk => ?_⟩
  exact funext fun x => (hk.2 x (g x)).mpr ((graph' x _).mp rfl)

end JetGeometry
