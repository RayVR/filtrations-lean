import ContactMembership
import BundleEmbedding
import FractionalContact

/-!
# Pullback on the closed cone

A rational map with finite fibres acts by an isometric cone
embedding. This does not require rational preimages of the marks.
When the marked fibres split, the formula for their weighted
preimages holds for the whole bundle filtration.
-/

noncomputable section
open NumberField CatZeroCone MetricLatticeHom ParabolicBundle LimitBundleFiltration Filter
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω Ψ : LimitBundleFiltration A} {φ : RationalMap F}

/-- The reciprocal image of the old marks can be discarded.
Full contact survives at every other point. -/
theorem hn_pullback_mem (esc : Tendsto φ cofinite cofinite)
    (member : Ω ∈ hnClosure A) : Ω.pullback φ ∈ hnClosure A := by
  let f := fun x : LimitBundleFiltration A => x.pullback φ
  have contract : IsNormPreservingContraction f :=
    isNormPreservingContraction_mapUltralimit (Subbundle.pullback φ)
  have cont : Continuous f := (LipschitzWith.mk_one contract.dist_le).continuous
  change Ω ∈ f ⁻¹' hnClosure A
  refine closure_minimal ?_ ((adelic_subcone A).isClosed.preimage cont) member
  rintro _ ⟨I,fin,ν,z,c,rfl⟩
  rw [Set.mem_preimage,contract.map_smul]
  refine hnClosure_smul ?_ c
  let h := hnFiltration ν z
  let t := (Nat.card I + 1 : ℝ≥0)⁻¹
  have pos : 0 < t := by unfold t; positivity
  have scale : t * Nat.card I ≤ 1+t :=
    le_add_right (inv_mul_le_one_of_le₀ le_self_add zero_le)
  have finite : h.HasFiniteDegree := (isGradientOn_hnFiltration ν z).mem
  refine mem_of_frequent_contact (finite.pullback φ) pos ?_
  apply Filter.Eventually.frequently
  filter_upwards [esc.eventually (Set.finite_range ν).eventually_cofinite_notMem] with s off
  rw [fibre_pullback,norm_pullback]
  exact (adelic_full_contact z off scale).trans
    (contact_preimage (φ := φ) (s := s) rfl _ h)

/-- Even if the map omits infinitely many rational values,
cofinite convergence of the fibre pairings still applies. -/
theorem pullback_embedding (A : FiltrationCone F) (esc : Tendsto φ cofinite cofinite) :
    letI := (adelic_subcone A).catZeroCone
    IsConeEmbedding (fun x : hnClosure A =>
      (⟨x.val.pullback φ,hn_pullback_mem esc x.property⟩ : hnClosure A)) := by
  let inst := (adelic_subcone A).catZeroCone
  have lim {a b : LimitBundleFiltration A} (ha : a ∈ hnClosure A) (hb : b ∈ hnClosure A) :=
    closure_inner (X := A) (by
      intro I _ ν z s off t le
      exact adelic_full_contact z off le) ha hb
  refine ⟨fun x y => ?_⟩
  change ⟪x.val.pullback φ,y.val.pullback φ⟫ = ⟪x.val,y.val⟫
  refine tendsto_nhds_unique (lim (hn_pullback_mem esc x.property)
    (hn_pullback_mem esc y.property)) ?_
  simpa only [Function.comp_def,fibre_pullback] using (lim x.property y.property).comp esc

/-- If the rational preimages account for the full degree,
their multiplicities are exactly the factors in the pullback formula. -/
theorem hn_pullback {I J : Type} [Fintype I] [Fintype J]
    {ν : I ↪ OnePoint F} {μ : J ↪ OnePoint F} {j : J → I} {m : J → ℕ}
    (esc : Tendsto φ cofinite cofinite) (cover : φ.HasFibres μ ν j m) (z : I → A) :
    hnFiltration μ (fun w => (m w : ℝ≥0) • z (j w)) =
      (φ.degree : ℝ≥0) • (hnFiltration ν z).pullback φ := by
  have mem {L : Type} [Fintype L] (u : L ↪ OnePoint F) (x : L → A) :
      hnFiltration u x ∈ hnClosure A := subset_closure ⟨L,inferInstance,u,x,1,(one_smul ..).symm⟩
  have lim := closure_distance (X := A) (by
    intro L _ u x s off t le
    exact adelic_full_contact x off le)
    (mem μ (fun w => (m w : ℝ≥0) • z (j w)))
    (hnClosure_smul (hn_pullback_mem esc (mem ν z)) φ.degree)
  apply dist_eq_zero.mp
  refine tendsto_nhds_unique lim (tendsto_const_nhds.congr' (Eventually.of_forall fun p => ?_))
  simp only [fibre_smul,fibre_pullback,fibre_hnFiltration_pullback z p cover,dist_self]

end JetGeometry
