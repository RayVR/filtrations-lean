import NormTransport
import ClosedGraph
import BundleEmbedding

/-!
# A single cone map for every marked system

Two systems can agree under the given map except for finitely
many indices. Sampling away from those exceptions forces
agreement even there. This removes the restriction on the last
mark in the one-point test.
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

variable {X Y : LimitBundleFiltration A} {V W : LimitBundleFiltration B}

include same

theorem paired_inner (hx : X ∈ hnClosure A) (hy : Y ∈ hnClosure A)
    (hv : V ∈ hnClosure B) (hw : W ∈ hnClosure B)
    (first : ∀ᶠ i in cofinite, V.fibre (q i) = f (X.fibre (p i)))
    (second : ∀ᶠ i in cofinite, W.fibre (q i) = f (Y.fibre (p i))) :
    ⟪V,W⟫ = ⟪X,Y⟫ := by
  have l := (closure_inner (by
    intro I _ ν z s off t le
    exact adelic_full_contact z off le) hx hy).comp p.injective.tendsto_cofinite
  have r := (closure_inner (by
    intro I _ ν z s off t le
    exact adelic_full_contact z off le) hv hw).comp q.injective.tendsto_cofinite
  refine tendsto_nhds_unique_of_eventuallyEq r l ?_
  filter_upwards [first,second] with i hi hj
  simp only [Function.comp_apply,hi,hj,(weights_from_norms same).map_inner]

private theorem mean_from_norms {I : Type} [Fintype I] (e : I ↪ L)
    (x : I → A) (y : I → B) (t : ℝ≥0) (eq : ∀ i, y i = f (x i))
    {s : L} (off : s ∉ Set.range e) :
    (meanHNFiltration y (e.trans q) t).fibre (q s) =
      f ((meanHNFiltration x (e.trans p) t).fibre (p s)) := by
  have iso := weights_from_norms same
  have comp : (fun i => t • y i) = f ∘ (fun i => t • x i) :=
    funext fun i => by simp only [Function.comp_apply,eq,iso.map_smul]
  rw [meanHNFiltration,meanHNFiltration,fibre_smul,fibre_smul,comp,
    fibre_from_norms same e _ off,iso.map_smul]

theorem all_from_cofinite (hx : X ∈ hnClosure A) (hv : V ∈ hnClosure B)
    (eq : ∀ᶠ i in cofinite, V.fibre (q i) = f (X.fibre (p i))) (s : L) :
    V.fibre (q s) = f (X.fibre (p s)) := by
  obtain ⟨u,agree⟩ := (eq.and (eventually_cofinite_ne s)).exists_embedding
  have l := (sparse_reconstruction (by
    intro I _ ν z a off t le
    exact adelic_full_contact z off le) (u.trans p)).mp hx
  have r := (sparse_reconstruction (by
    intro I _ ν z a off t le
    exact adelic_full_contact z off le) (u.trans q)).mp hv
  have a := ((continuous_fibre (q s)).tendsto _).comp r
  have b := ((weights_from_norms same).isometry.continuous.tendsto _).comp
    (((continuous_fibre (p s)).tendsto _).comp l)
  refine tendsto_nhds_unique_of_eventuallyEq a b (Eventually.of_forall fun n => ?_)
  let e : Fin ((n+1)^2) ↪ L := Fin.valEmbedding.trans u
  exact mean_from_norms same e (fun i => X.fibre (p (e i))) (fun i => V.fibre (q (e i)))
    ((↑(n+1 : ℕ) : ℝ≥0)⁻¹) (fun i => (agree i.val).1) (fun ⟨i,h⟩ => (agree i.val).2 h)

/-- This includes every one of the old marks. -/
theorem marked_from_norms {I : Type} [Fintype I] (e : I ↪ L) (z : I → A) (s : L) :
    (hnFiltration (e.trans q) (f ∘ z)).fibre (q s) =
      f ((hnFiltration (e.trans p) z).fibre (p s)) := by
  apply all_from_cofinite same
  · exact subset_closure ⟨I,inferInstance,_,_,1,(one_smul ..).symm⟩
  · exact subset_closure ⟨I,inferInstance,_,_,1,(one_smul ..).symm⟩
  exact (Set.finite_range e).eventually_cofinite_notMem.mono fun _ off =>
    fibre_from_norms same e z off

end JetGeometry
