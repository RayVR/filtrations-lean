import CenteredFibres

/-!
# Independent sums of bundle filtrations

The two variables may be visible on different infinite sets.
Then their centered fibres are orthogonal everywhere. The global
inner product vanishes as well. This gives additivity of
evaluation, including at a point carrying a weight.
-/

noncomputable section
open NumberField CatZeroCone ParabolicBundle LimitBundleFiltration Filter FiltrationCone
open Discrete ModP ModP.EntropyCone Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F α β : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω Ψ : LimitBundleFiltration A} {Z : SampleSpace → α} {Y : SampleSpace → β}

/-- Independence can be certified from samples on disjoint sets.
Each sample records centering and dependence on one variable. -/
theorem independent_bundles (ind : Independent Z Y)
    (left : Ω ∈ hnClosure A) (right : Ψ ∈ hnClosure A)
    (a : ∃ᶠ p in cofinite, IsCentered (Ω.fibre p) ∧ DependsOnVar (Ω.fibre p) Z)
    (b : ∃ᶠ p in cofinite, IsCentered (Ψ.fibre p) ∧ DependsOnVar (Ψ.fibre p) Y) :
    ⟪Ω,Ψ⟫ = 0 ∧ ∀ p : OnePoint F, ⟪Ω.fibre p,Ψ.fibre p⟫ = 0 ∧
      (Ω ∔ Ψ).fibre p = Ω.fibre p ∔ Ψ.fibre p := by
  have zero (p : OnePoint F) : ⟪Ω.fibre p,Ψ.fibre p⟫ = 0 :=
    EntropyCone.inner_eq_zero ind _ (centered_fibres left (a.mono fun _ h => h.1) p).mem
      _ (centered_fibres right (b.mono fun _ h => h.1) p).mem
      (depends_fibres left (a.mono fun _ h => h.2) p)
      (depends_fibres right (b.mono fun _ h => h.2) p)
  have total : ⟪Ω,Ψ⟫ = 0 :=
    tendsto_nhds_unique (closure_inner (X := A) (by
      intro I _ ν z s off t le
      exact adelic_full_contact z off le) left right)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun p => (zero p).symm))
  refine ⟨total,fun p => ⟨zero p,?_⟩⟩
  have contract : IsNormPreservingContraction (fun x : LimitBundleFiltration A => x.fibre p) :=
    ⟨fun x => norm_fibre x p,fun x y => dist_fibre_le x y p⟩
  exact contract.map_coneAdd_of_inner_le ((zero p).trans total.symm).le

/-- The public addition law away from the marks implies an
identity of whole filtrations, hence an identity at all marks. -/
theorem independent_hn {I : Type} [Fintype I] (ν : I ↪ OnePoint F)
    {x y : I → A} [∀ i, IsCentered (x i)] [∀ i, IsCentered (y i)]
    (ind : Independent Z Y) (hx : ∀ i, DependsOnVar (x i) Z)
    (hy : ∀ i, DependsOnVar (y i) Y) :
    let h := hnFiltration ν x
    let k := hnFiltration ν y
    let w := hnFiltration ν fun i => x i ∔ y i
    w = h ∔ k ∧ ⟪h,k⟫ = 0 ∧ ∀ p, w.fibre p = h.fibre p ∔ k.fibre p := by
  intro h k w
  have mem (z : I → A) : hnFiltration ν z ∈ hnClosure A :=
    subset_closure ⟨I,inferInstance,ν,z,1,(one_smul ..).symm⟩
  have off := (Set.finite_range ν).eventually_cofinite_notMem
  obtain ⟨zero,add⟩ := independent_bundles ind (mem x) (mem y)
    (off.frequently.mono fun p hp => ⟨isCentered_fibre_hnFiltration hp,depends_fibre hx p⟩)
    (off.frequently.mono fun p hp => ⟨isCentered_fibre_hnFiltration hp,depends_fibre hy p⟩)
  have sum : h ∔ k ∈ hnClosure A := (adelic_subcone A).coneAdd_mem _ (mem x) _ (mem y)
  have lim := closure_distance (X := A) (by
    intro J _ μ z s avoid t le
    exact adelic_full_contact z avoid le) (mem (fun i => x i ∔ y i)) sum
  have eq : w = h ∔ k := by
    apply dist_eq_zero.mp
    refine tendsto_nhds_unique lim (tendsto_const_nhds.congr' ?_)
    filter_upwards [off] with p hp
    exact (dist_eq_zero.mpr ((fibre_hnFiltration_coneAdd hp ind hx hy).trans (add p).2.symm)).symm
  exact ⟨eq,zero,fun p => by rw [eq]; exact (add p).2⟩

end JetGeometry
