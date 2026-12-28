import New.ModP.ParabolicBundle.HNFiltration.FullContact

/-!
# Full contact in an arbitrary positive unit

Place a multiple of a fibre at its own point. The norm of the
new filtration increases by the expected factor, also after
division by the common unit of all weights.
-/

noncomputable section
open ParabolicBundle LimitBundleFiltration CatZeroCone RankModule
open scoped NNReal

namespace JetGeometry

variable {p : ℕ} [Fact p.Prime] {N : RankModule 𝔽̄_[p]} {I : Type} [Fintype I]

/-- The bound uses the total number of old marks. It therefore
works even when the choice of a chart at each prime varies. -/
theorem contact_in_unit (ν : I ⊕ Unit ↪ OnePoint 𝔽̄_[p]) (y : I → N.Filtration)
    (r : OnePoint 𝔽̄_[p]) {c t : ℝ≥0} (pos : 0 < c) (le : t * Nat.card I ≤ 1+t) :
    let x := hnFibreInUnit c (.trans .inl ν) y (ν (.inr ()))
    ‖hnFibreInUnit c ν (Sum.elim y fun _ => t • x) r‖ = (1+t : ℝ≥0) * ‖x‖ := by
  intro x
  let s := ν (.inr ())
  let μ := (Function.Embedding.inl : I ↪ I ⊕ Unit).trans ν
  let z (i) := c • y i
  have off : s ∉ Set.range μ := by
    rintro ⟨i,eq⟩
    exact Sum.inl_ne_inr (ν.injective eq)
  have split : ⇑ν = Sum.elim μ fun _ => s := by funext i; cases i <;> rfl
  have few : t * {i | μ i ≠ .infty}.ncard ≤ 1+t :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Set.ncard_le_card _)) zero_le).trans le
  have norm := fibre_hnFiltration_add_fibre z off split few
  have weights : (fun i => c • (Sum.elim y fun _ : Unit => t • x) i) =
      Sum.elim z fun _ => t • (hnFiltration μ z).fibre s := by
    funext i
    cases i with
    | inl i => rfl
    | inr j =>
      change c • t • c⁻¹ • (hnFiltration μ z).fibre s = _
      rw [smul_comm c t,smul_inv_smul₀ pos.ne']
      rfl
  change ‖c⁻¹ • (hnFiltration ν (fun i => c • (Sum.elim y fun _ : Unit => t • x) i)).fibre r‖ =
    ((1+t : ℝ≥0) : ℝ) * ‖c⁻¹ • (hnFiltration μ z).fibre s‖
  rw [weights,CatZeroCone.norm_smul,CatZeroCone.norm_smul,norm_fibre_hnFiltration,
    ← norm_fibre_hnFiltration ν _ s,norm,CatZeroCone.norm_smul,mul_left_comm]

end JetGeometry
