import MarkPenalty
import SparseReconstruction

/-!
# Maps that preserve the squared norms of marked filtrations

Point sets may be proper infinite subsets of two projective
lines. One and two marks recover the inner product on weights.
An additional mark determines the value of a finite system
away from its marks.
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

theorem weights_from_norms : IsConeEmbedding f := by
  let u : Unit ↪ L := ⟨fun _ => Infinite.natEmbedding L 0,Function.injective_of_subsingleton _⟩
  let v : Fin 2 ↪ L := Fin.valEmbedding.trans (Infinite.natEmbedding L)
  have norm (x : A) : ‖f x‖^2 = ‖x‖^2 := by
    simpa only [hnFiltration_punit,norm_const,Function.comp_apply] using same u (fun _ => x)
  constructor
  intro x y
  have pair := same v ![x,y]
  rw [hnFiltration_fin_two,hnFiltration_fin_two,norm_const,norm_const] at pair
  change ‖f x ∔ f y‖^2 = ‖x ∔ y‖^2 at pair
  rw [norm_coneAdd_sq,norm_coneAdd_sq,norm,norm] at pair
  linarith only [pair]

theorem fibre_from_norms {I : Type} [Fintype I] (e : I ↪ L) (z : I → A)
    {s : L} (off : s ∉ Set.range e) :
    (hnFiltration (e.trans q) (f ∘ z)).fibre (q s) =
      f ((hnFiltration (e.trans p) z).fibre (p s)) := by
  let μ : I ⊕ Unit ↪ L := ⟨Sum.elim e fun _ => s,
    e.injective.sumElim (Function.injective_of_subsingleton _) fun i _ he => off ⟨i,he⟩⟩
  let t : ℝ≥0 := (↑(Nat.card I) + 1 : ℝ≥0)⁻¹
  have pos : 0 < t := by unfold t; positivity
  have le : t * Nat.card I ≤ 1 + t := by
    have h : t * ((Nat.card I : ℝ≥0) + 1) = 1 := inv_mul_cancel₀ (by positivity)
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) pos.le).trans
      (h.le.trans (le_add_of_nonneg_right pos.le))
  let u := (hnFiltration (e.trans p) z).fibre (p s)
  have iso := weights_from_norms same
  have comp : Sum.elim (f ∘ z) (fun _ : Unit => t • f u) =
      f ∘ Sum.elim z (fun _ => t • u) := by
    funext i
    cases i with
    | inl => rfl
    | inr => exact (iso.map_smul ..).symm
  symm
  apply (mark_maximum (μ.trans q) (f ∘ z) (f u) pos le).mp
  change ‖hnFiltration (μ.trans q) _‖^2 = (1+(t:ℝ)) *
    (‖hnFiltration (e.trans q) (f ∘ z)‖^2 + t * ‖f u‖^2)
  rw [comp,same μ,same e,iso.norm_map]
  exact (mark_maximum (μ.trans p) z u pos le).mpr rfl

end JetGeometry
