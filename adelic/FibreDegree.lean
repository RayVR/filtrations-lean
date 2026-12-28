import NormLoss

/-!
# Exact recovery of the degree without local degree functions

Any infinite set suffices. For a fixed total mass, the scale
of the test can be arbitrarily small. The sample itself is
allowed to depend on the mass and the required accuracy.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration CatZeroCone Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω P : LimitBundleFiltration A} {S : Set (OnePoint F)} {D : ℝ}

theorem scalar_bound (price : Ω.DegreeLE D) {I : Type} [Fintype I]
    (ν : I ↪ OnePoint F) (z : I → A) :
    (∑ i, localParabolicDegree (ν i) (z i) Ω) ≤ D + ‖Ω‖ * ‖hnFiltration ν z‖ := by
  have le := (parabolicDegree_le_inner_hnFiltration ν z (degreeLE_iff.mp price).1).trans
    (inner_le_norm_mul_norm ..)
  rw [parabolicDegree,sub_le_iff_le_add'] at le
  exact le.trans (add_le_add_left price.degree_le _)

local notation "step" n:max => (((n+1 : ℕ) : ℝ≥0)⁻¹)

/-- Even one sequence with a suitable upper bound on norm loss
forces the degree bound. The points may vary at each step. -/
theorem degree_of_loss (member : Ω ∈ hnClosure A)
    (samples : ∀ n : ℕ, ∃ (k : ℕ) (t : ℝ≥0) (ν : Fin (k+1) ↪ OnePoint F),
      0 < t ∧ t ≤ step n ∧ ((n+1 : ℕ) : ℝ) ≤ (Fintype.card (Fin (k+1)) : ℝ) * t ∧
        normLoss Ω ν t ≤ D + (step n : ℝ)) :
    Ω.DegreeLE D := by
  choose k t ν data using samples
  have small : Tendsto (fun n : ℕ => step n) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have shrinks : Tendsto t atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small
      (fun n => (data n).1.le) (fun n => (data n).2.1)
  have grows : Tendsto (fun n => (Fintype.card (Fin (k n+1)) : ℝ) * t n) atTop atTop :=
    tendsto_atTop_mono (fun n => (data n).2.2.1)
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have limit := (hn_reconstruction (J := fun n => Fin (k n+1)) ν t
    (Eventually.of_forall fun n => (data n).1) shrinks grows (by
      intro I _ μ z s off r le
      exact adelic_full_contact z off le)).mp member
  have cost : Tendsto (fun n : ℕ => D + (step n : ℝ)) atTop (𝓝 D) := by
    simpa using (NNReal.tendsto_coe.mpr small).const_add D
  exact (isClosed_degreeLE A).mem_of_tendsto (limit.prodMk_nhds cost)
    (Eventually.of_forall fun n => (norm_loss_lower Ω (ν n) (t n) (data n).1).mono
      (data n).2.2.2)

/-- The exact degree can be tested just in the directions of
the observed fibres, at a common scale for each sample. -/
theorem degree_iff_fibre_tests (member : Ω ∈ hnClosure A) (many : S.Infinite) :
    Ω.DegreeLE D ↔ ∀ {I : Type} [Fintype I] (ν : I ↪ OnePoint F), (∀ i, ν i ∈ S) →
      ∀ t : ℝ≥0, 0 < t → (∑ i, localParabolicDegree (ν i) (t • Ω.fibre (ν i)) Ω) ≤
        D + ‖Ω‖ * ‖hnFiltration ν (fun i => t • Ω.fibre (ν i))‖ := by
  refine ⟨fun price _ _ ν _ _ _ => scalar_bound price ν _,fun bound => ?_⟩
  apply degree_of_loss member
  intro n
  have pos : 0 < step n := by positivity
  obtain ⟨k,t,ν,tp,small,eq,_,le⟩ := small_loss_sample member many bound
    (M := ((n+1 : ℕ) : ℝ)) (by positivity) (ε := (step n : ℝ)) (by positivity) pos
  exact ⟨k,t,ν,tp,small,eq.ge,le⟩

/-- The sharp intercept for the norm of the marked filtration
requires no inner products against the unknown input. -/
theorem degree_iff_scalar (member : Ω ∈ hnClosure A) (many : S.Infinite) :
    Ω.DegreeLE D ↔ ∀ {I : Type} [Fintype I] (ν : I ↪ OnePoint F), (∀ i, ν i ∈ S) →
      ∀ z : I → A, (∑ i, localParabolicDegree (ν i) (z i) Ω) ≤
        D + ‖Ω‖ * ‖hnFiltration ν z‖ :=
  ⟨fun price _ _ ν _ => scalar_bound price ν,fun h =>
    (degree_iff_fibre_tests member many).mpr fun ν inside _ _ => h ν inside _⟩

/-- This criterion needs neither the local degree functions
nor the global norm as separate data. The norm equals that
of any one of the sampled fibres. -/
theorem degree_iff_norm_loss (member : Ω ∈ hnClosure A) (many : S.Infinite) :
    Ω.DegreeLE D ↔ ∀ M ε : ℝ, 0 < M → 0 < ε → ∀ δ : ℝ≥0, 0 < δ →
      ∃ (n : ℕ) (t : ℝ≥0) (ν : Fin (n+1) ↪ OnePoint F), 0 < t ∧ t ≤ δ ∧
        (Fintype.card (Fin (n+1)) : ℝ) * t = M ∧ (∀ i, ν i ∈ S) ∧ normLoss Ω ν t ≤ D + ε := by
  refine ⟨fun h _ _ mp ep _ dp => small_loss_sample member many
    ((degree_iff_fibre_tests member many).mp h) mp ep dp,fun sample => ?_⟩
  apply degree_of_loss member
  intro n
  obtain ⟨k,t,ν,tp,small,eq,_,le⟩ := sample ((n+1 : ℕ) : ℝ) (step n : ℝ)
    (by positivity) (by positivity) (step n) (by positivity)
  exact ⟨k,t,ν,tp,small,eq.ge,le⟩

end JetGeometry
