import ConeFromNorms
import FibreDegree

/-!
# The degree determined by the squared norm data

The degree can be infinite. Equality of every real upper
bound avoids a convention for the value in that case.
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

variable {X : LimitBundleFiltration A} {Y : LimitBundleFiltration B}

private theorem degree_on_indices (p : L ↪ OnePoint F) (hx : X ∈ hnClosure A) (D : ℝ) :
    X.DegreeLE D ↔ ∀ M ε : ℝ, 0 < M → 0 < ε → ∀ δ : ℝ≥0, 0 < δ →
      ∃ (n : ℕ) (t : ℝ≥0) (e : Fin (n+1) ↪ L), 0 < t ∧ t ≤ δ ∧
        (Fintype.card (Fin (n+1)) : ℝ) * t = M ∧ normLoss X (e.trans p) t ≤ D + ε := by
  rw [degree_iff_norm_loss hx (Set.infinite_range_of_injective p.injective)]
  constructor
  · intro test M ε pos ep δ dp
    obtain ⟨n,t,ν,tp,small,eq,inside,le⟩ := test M ε pos ep δ dp
    choose a ha using inside
    let e : Fin (n+1) ↪ L := ⟨a,fun i j h => ν.injective
      ((ha i).symm.trans ((congrArg p h).trans (ha j)))⟩
    have full : e.trans p = ν := Function.Embedding.ext ha
    exact ⟨n,t,e,tp,small,eq,by rwa [full]⟩
  intro test M ε pos ep δ dp
  obtain ⟨n,t,e,tp,small,eq,le⟩ := test M ε pos ep δ dp
  exact ⟨n,t,e.trans p,tp,small,eq,fun i => ⟨e i,rfl⟩,le⟩

include same

theorem loss_from_norms (eq : ∀ i, Y.fibre (q i) = f (X.fibre (p i)))
    {J : Type} [Fintype J] (e : J ↪ L) (t : ℝ≥0) :
    normLoss Y (e.trans q) t = normLoss X (e.trans p) t := by
  have iso := weights_from_norms same
  obtain ⟨i⟩ := (inferInstance : Nonempty L)
  have norm : ‖Y‖ = ‖X‖ := by
    rw [← norm_fibre Y (q i),eq,iso.norm_map,norm_fibre]
  have weights : (fun j => t • Y.fibre ((e.trans q) j)) =
      f ∘ (fun j => t • X.fibre ((e.trans p) j)) := by
    funext j
    rw [Function.comp_apply,Function.Embedding.trans_apply,Function.Embedding.trans_apply,
      eq,iso.map_smul]
  unfold normLoss meanHNFiltration
  rw [norm,CatZeroCone.norm_smul,CatZeroCone.norm_smul,mul_pow,mul_pow,weights,same e]

theorem degree_from_norms (hx : X ∈ hnClosure A) (hy : Y ∈ hnClosure B)
    (eq : ∀ i, Y.fibre (q i) = f (X.fibre (p i))) (D : ℝ) :
    Y.DegreeLE D ↔ X.DegreeLE D := by
  rw [degree_on_indices q hy,degree_on_indices p hx]
  simp only [loss_from_norms same eq]

end JetGeometry
