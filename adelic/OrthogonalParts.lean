import PartialTaylor

/-!
# The loss from omitted orthogonal profiles

When the profiles are orthogonal, the curve of any subfamily
meets all lower bounds for its members. Its squared distance
to the whole curve equals the sum of the omitted squared norms.
The curve of the subfamily is the unique solution of smallest norm
for just those observations. No lower bounds for omitted parts
enter the comparison.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration FiltrationCone CatZeroCone
open ModP DigitProfile SpectralMeasure Discrete Filter
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F I κ : Type} [Field F] [NumberField F] [Fintype I] [DecidableEq I] [Fintype κ]
  {A : FiltrationCone F} {P : PolynomialCoords κ} {a : I → κ → DigitProfile}
  {γ : κ → DigitProfile} {W : SampleSpace → κ → 𝓞 F} {L : I → ℝ}
  {s : ℕ ↪ 𝓞 F} {u : I → ℕ ↪ 𝓞 F} {t : I → ℝ≥0} {Ω : LimitBundleFiltration A}

local notation "nodes(" i ")" =>
  Function.Embedding.trans (u i) (Function.Embedding.mk OnePoint.some OnePoint.coe_injective)
local notation "tests" c:max =>
  (fun q y b => IsLocalDegreeCondition (A := A) P c W q b y)

/-- Each part has its own sequence of centres. Keep the lower bounds
for parts in S and replace the others by zero, up to a fixed loss. -/
theorem omit_parts (many : ∀ j, A.HasFullNorm γ (P.chart (s j) ∘ W))
    (chain : ∀ i, P.IsChain Interlaced (a i)) (total : ∑ i, a i = γ)
    (orth : ∀ i j, profileInner (a i) (a j) = if i = j then L j else 0)
    (samples : ∀ i j, A.HasFullNorm (a i) (P.chart (u i j) ∘ W))
    (pos : ∀ i, 0 < t i) (small : ∀ i, P.HasSmallGaps (t i • a i))
    (whole : Ω.MeetsConditions (tests γ) (P.orbitDegreeBound γ)) (norm : ‖Ω‖ ≤ profileNorm γ)
    (S : Finset I) :
    let B (i : I) (n : ℕ) (Z : LimitBundleFiltration A) :=
      parabolicDegree (markedPointEmbedding (block nodes(i) n).injective)
        (fun j : Fin (n+1) => t i • A.digitPoint (a i) (P.chart (u i (n+j)) ∘ W)) Z
    ∃ Ψ : LimitBundleFiltration A, Ψ.HasFiniteDegree ∧ ‖Ψ‖^2 = ∑ i ∈ S, L i ∧
      dist Ψ Ω^2 = ‖Ω‖^2 - ‖Ψ‖^2 ∧
      (∃ d : ℝ, ∀ i n, mass (t i) n * (if i ∈ S then L i else 0) - d ≤ B i n Ψ) ∧
      ∀ (Z : LimitBundleFiltration A) (d ε : I → ℝ), Z.HasFiniteDegree →
        (∀ i ∈ S, ∃ᶠ n in atTop, mass (t i) n * (L i - ε i) - d i ≤ B i n Z) →
        dist Z Ψ^2 ≤ ‖Z‖^2 - ‖Ψ‖^2 + 2*∑ i ∈ S, ε i := by
  intro B
  let c := ∑ i ∈ S, a i
  have le : c ≤ γ := by
    rw [← total]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => zero_le)
  have compact := (many 0).isCompactlySupported.of_le le
  have pair (i : I) : profileInner c (a i) = if i ∈ S then L i else 0 := by
    rw [profileInner_sum_left compact]
    simp [orth]
  have all (i : I) : profileInner γ (a i) = L i := by
    have h := (many 0).isCompactlySupported
    rw [← total] at h ⊢
    rw [profileInner_sum_left h]
    simp [orth]
  have diag : profileInner c c = ∑ i ∈ S, L i := by
    rw [profileInner_sum_left compact]
    exact Finset.sum_congr rfl fun i hi => by rw [profileInner_comm,pair,ite_eq_left hi]
  have joint : profileInner c γ = profileInner c c := by
    rw [diag,profileInner_sum_left compact]
    exact Finset.sum_congr rfl fun i _ => by rw [profileInner_comm,all]
  have good (j : ℕ) := (many j).of_le le
  have part : P.IsChain Interlaced c := interlaced_sum chain S
  have wholeChain : P.IsChain Interlaced γ := total ▸ interlaced_sum chain Finset.univ
  have result := partial_taylor (I := ↥S) (a := fun i => a i.1) (s := s)
    (u := fun i => u i.1) (t := fun i => t i.1) good (fun i => chain i.1)
    (Finset.sum_coe_sort S a) (fun i => samples i.1) (fun i => pos i.1) (fun i => small i.1)
  obtain ⟨Ψ,h,length,_,estimate⟩ := result
  have size : ‖Ψ‖^2 = profileInner c c := by rw [length,profileNorm_sq]
  have eq := (global_inner many part wholeChain le le_rfl h length.le whole norm).trans joint
  refine ⟨Ψ,h.finite,size.trans diag,?_,⟨P.orbitDegreeBound c,fun i n => ?_⟩,?_⟩
  · rw [dist_sq_eq,eq,← size]
    ring
  · rw [← pair]
    exact sample_contact (v := u i) h (samples i) (small i) n
  intro Z d ε finite hit
  rw [← Finset.sum_coe_sort S ε]
  apply estimate Z (fun i => d i.1) (fun i => ε i.1) finite
  intro i
  rw [pair,ite_eq_left i.property]
  exact hit i.1 i.property

end JetGeometry
