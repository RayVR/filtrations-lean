import SamplePairing
import TaylorParts

/-!
# Recovery of a Taylor filtration from separate sets of centres

The total profile is a finite sum of interlaced profiles.
Each part can use a different set of observations, even if no
centre is common to two sets. The observations are lower bounds
for parabolic degrees, not values of the individual fibres.

One reference sequence must have full norm for the total profile.
Each observation sequence needs full norm only for its own part.
The reference sequence need not supply any observations.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration FiltrationCone CatZeroCone
open ModP DigitProfile SpectralMeasure Discrete Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F I κ : Type} [Field F] [NumberField F] [Fintype I] [Fintype κ]
  {A : FiltrationCone F} {P : PolynomialCoords κ} {a : I → κ → DigitProfile}
  {γ : κ → DigitProfile} {W : SampleSpace → κ → 𝓞 F}
  {s : ℕ ↪ 𝓞 F} {u : I → ℕ ↪ 𝓞 F} {t : I → ℝ≥0}

local notation "nodes(" i ")" =>
  Function.Embedding.trans (u i) (Function.Embedding.mk OnePoint.some OnePoint.coe_injective)
local notation "values(" i ")" =>
  (fun j : ℕ => A.digitPoint (a i) (P.chart (u i j) ∘ W))
local notation "tests" c:max =>
  (fun q y b => IsLocalDegreeCondition (A := A) P c W q b y)

omit [Fintype I] in
/-- Test the curve of one profile with measurements of any other
profile that meets the gap and norm conditions. -/
theorem sample_contact {v : ℕ ↪ 𝓞 F} {c : κ → DigitProfile} {r : ℝ≥0}
    {Ω : LimitBundleFiltration A} {d : ℝ}
    (meets : Ω.MeetsConditions (tests γ) d)
    (samples : ∀ j, A.HasFullNorm c (P.chart (v j) ∘ W)) (gap : P.HasSmallGaps (r • c))
    (n : ℕ) :
    mass r n * profileInner γ c - d ≤
      parabolicDegree (markedPointEmbedding
        (block (v.trans (Function.Embedding.mk OnePoint.some OnePoint.coe_injective)) n).injective)
        (fun j : Fin (n+1) => r • A.digitPoint c (P.chart (v (n+j)) ∘ W)) Ω := by
  let p := v.trans (Function.Embedding.mk OnePoint.some OnePoint.coe_injective)
  have localTest (j : ℕ) :
      (tests γ) (p j) (r • A.digitPoint c (P.chart (v j) ∘ W)) (r * profileInner γ c) := by
    rw [← digitPoint_smul,← profileInner_smul_right]
    exact ((samples j).of_le_smul fun _ => le_rfl).isLocalDegreeCondition_digitPoint gap
  have ok (j : Fin (n+1)) :
      (tests γ) (block p n j) (r • A.digitPoint c (P.chart (v (n+j)) ∘ W))
        (r * profileInner γ c) := localTest (n+j)
  simpa [p,mass,mul_assoc] using meets.sum_sub_le ok (block p n).injective

/-- The target meets every sample bound with a fixed degree allowance.
For a comparison filtration, each part needs the bound only at unbounded
sample sizes. An additive loss per sample can vary with the part. -/
theorem partial_taylor (many : ∀ j, A.HasFullNorm γ (P.chart (s j) ∘ W))
    (chain : ∀ i, P.IsChain Interlaced (a i)) (total : ∑ i, a i = γ)
    (samples : ∀ i j, A.HasFullNorm (a i) (P.chart (u i j) ∘ W))
    (pos : ∀ i, 0 < t i) (small : ∀ i, P.HasSmallGaps (t i • a i)) :
    let B (i : I) (n : ℕ) (Ψ : LimitBundleFiltration A) :=
      parabolicDegree (markedPointEmbedding (block nodes(i) n).injective)
        (fun j : Fin (n+1) => t i • values(i) (n+j)) Ψ
    ∃ Ω : LimitBundleFiltration A, Ω.MeetsConditions (tests γ) (P.orbitDegreeBound γ) ∧
      ‖Ω‖ = profileNorm γ ∧
      (∀ i n, mass (t i) n * profileInner γ (a i) - P.orbitDegreeBound γ ≤ B i n Ω) ∧
      ∀ (Ψ : LimitBundleFiltration A) (d ε : I → ℝ), Ψ.HasFiniteDegree →
        (∀ i, ∃ᶠ n in atTop,
          mass (t i) n * (profileInner γ (a i) - ε i) - d i ≤ B i n Ψ) →
        dist Ψ Ω^2 ≤ ‖Ψ‖^2 - ‖Ω‖^2 + 2*∑ i, ε i := by
  intro B
  have whole : P.IsChain Interlaced γ := total ▸ interlaced_sum chain Finset.univ
  obtain ⟨Ω,meets,short⟩ := (unique_curve many whole).exists
  have norm := taylor_norm many whole meets short
  refine ⟨Ω,meets,norm,?_,?_⟩
  · exact fun i n => sample_contact (v := u i) meets (samples i) (small i) n
  intro Ψ d ε finite hit
  choose Y part using fun i => (unique_curve (samples i) (chain i)).exists
  have sum := taylor_parts many chain total meets short (fun i => (part i).1)
    (fun i => (part i).2)
  have lower (i : I) : profileInner γ (a i) - ε i ≤ ⟪Ψ,Y i⟫ := by
    have ok (j : ℕ) : (tests (a i)) (nodes(i) j)
        (t i • values(i) j) (t i * profileNorm (a i)^2) := taylor_test (samples i j) (small i)
    have lim := recover (pos i) (fun j => (samples i j).norm_eq) ok (part i).1 (part i).2
    exact sample_pairing (pos i) lim finite (hit i)
  have combined : ∑ i, (profileInner γ (a i) - ε i) ≤ ⟪Ψ,Ω⟫ := by
    rw [← sum]
    exact (Finset.sum_le_sum (fun i _ => lower i)).trans (sum_inner_le_inner_coneSum ..)
  have value : ∑ i, profileInner γ (a i) = ‖Ω‖^2 := by
    rw [norm,profileNorm_sq]
    have h := profileInner_sum_left (b := γ)
      (show IsCompactlySupported (∑ i, a i) by rw [total]; exact (many 0).isCompactlySupported)
    rw [total] at h
    simpa only [profileInner_comm γ] using h.symm
  rw [Finset.sum_sub_distrib,value] at combined
  rw [dist_sq_eq]
  linarith

end JetGeometry
