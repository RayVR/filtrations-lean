import AdelicContact

/-!
# One more mark recovers a fibre from squared norms

The maximum of the squared norm minus a fixed quadratic
penalty determines the unmarked fibre. The same inequality
controls the distance to it if the measured value has an error.
-/

noncomputable section
open NumberField IsDedekindDomain ParabolicBundle LimitBundleFiltration FiltrationCone
open CatZeroCone Discrete ModP Filter Topology
open scoped NNReal RealInnerProductSpace Matrix nonZeroDivisors

namespace JetGeometry
variable {F I J : Type} [Field F] [NumberField F] [Fintype I] [Fintype J]
  {A : FiltrationCone F}

variable {t : ℝ≥0}

theorem mark_penalty (μ : I ⊕ Unit ↪ OnePoint F) (z : I → A) (u : A) (t : ℝ≥0) :
    let h := hnFiltration (Function.Embedding.inl.trans μ) z
    ‖hnFiltration μ (Sum.elim z fun _ => t • u)‖^2 +
      t * dist (h.fibre (μ (.inr ()))) u ^ 2 ≤
        (1 + (t : ℝ)) * (‖h‖^2 + t * ‖u‖^2) := by
  intro h
  let s := μ (.inr ())
  have bound : ‖hnFiltration μ (Sum.elim z fun _ => t • u)‖ ^ 2 ≤
      ‖h‖^2 + 2 * localParabolicDegree s (t • u) h + ‖t • u‖^2 := by
    have est := norm_hnFiltration_sumElim_sq_le μ z fun _ => t • u
    simp only [Fintype.sum_unique] at est
    exact est
  have upper := localParabolicDegree_le_inner_fibre s (t • u) h
  rw [CatZeroCone.inner_smul_right] at upper
  rw [CatZeroCone.norm_smul] at bound
  rw [dist_sq_eq,norm_fibre]
  linarith only [bound,upper]

theorem mark_maximum (μ : I ⊕ Unit ↪ OnePoint F) (z : I → A) (u : A)
    (pos : 0 < t) (le : t * Nat.card I ≤ 1+t) :
    let h := hnFiltration (Function.Embedding.inl.trans μ) z
    ‖hnFiltration μ (Sum.elim z fun _ => t • u)‖^2 =
        (1 + (t : ℝ)) * (‖h‖^2 + t * ‖u‖^2) ↔
      u = h.fibre (μ (.inr ())) := by
  intro h
  constructor
  · intro eq
    have penalty := mark_penalty μ z u t
    dsimp only at penalty
    rw [eq] at penalty
    by_contra ne
    have lt : 0 < (t : ℝ) * dist (h.fibre (μ (.inr ()))) u ^ 2 :=
      mul_pos (by exact_mod_cast pos) (sq_pos_of_pos (dist_pos.mpr (Ne.symm ne)))
    linarith only [lt,penalty]
  rintro rfl
  have eq : ‖hnFiltration μ (Sum.elim z fun _ => t • h.fibre (μ (.inr ())))‖ =
      ((1+t : ℝ≥0) : ℝ) * ‖h‖ := adelic_contact_norm μ z le
  rw [eq,norm_fibre,NNReal.coe_add,NNReal.coe_one]
  ring

/-- If the old marks agree, an optimal extra weight for one
point tests any other point. -/
theorem mark_difference (μ ν : I ⊕ Unit ↪ OnePoint F)
    (same : ∀ i, μ (.inl i) = ν (.inl i)) (z : I → A)
    (le : t * Nat.card I ≤ 1+t) :
    let h := hnFiltration (Function.Embedding.inl.trans μ) z
    let u := h.fibre (μ (.inr ()))
    let w := Sum.elim z fun _ : Unit => t • u
    ‖hnFiltration ν w‖^2 + t * dist (h.fibre (ν (.inr ()))) u ^ 2 ≤
      ‖hnFiltration μ w‖^2 := by
  intro h u w
  have bound := mark_penalty ν z u t
  have eq : Function.Embedding.inl.trans μ = Function.Embedding.inl.trans ν :=
    Function.Embedding.ext same
  rw [← eq] at bound
  have norm : ‖hnFiltration μ w‖ = ((1+t : ℝ≥0) : ℝ) * ‖h‖ :=
    adelic_contact_norm μ z le
  rw [norm,NNReal.coe_add,NNReal.coe_one]
  apply bound.trans
  change (1+(t:ℝ)) * (‖h‖^2 + (t:ℝ) * ‖h.fibre (μ (.inr ()))‖^2) ≤ _
  rw [norm_fibre]
  exact le_of_eq (by ring)

end JetGeometry
