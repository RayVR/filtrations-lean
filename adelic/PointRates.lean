import TaylorPairing
import TaylorRates

/-!
# Rate constraints at individual centres

For supported profiles, a lower bound on infinitely many local
measurements is equivalent to the same bound everywhere. The
corresponding block constraints have the same feasible set.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration FiltrationCone CatZeroCone
open ModP DigitProfile SpectralMeasure Discrete Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F I κ : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}
  {P : PolynomialCoords κ} {a : I → κ → DigitProfile} {θ : DigitProfile}
  {W : SampleSpace → κ → 𝓞 F} {Ψ : LimitBundleFiltration A}
  {t : I → ℝ≥0} {b : I → ℝ}

local notation "L(" i ", " s ")" => localParabolicDegree ((s : F) : OnePoint F)
  (t i • A.digitPoint (a i) (P.chart (s : 𝓞 F) ∘ W)) Ψ

/-- Lower bounds at all centres give block estimates on every
sequence, with the degree of the competitor as the only loss. -/
theorem rates_of_pointwise (u : I → ℕ ↪ 𝓞 F) (finite : Ψ.HasFiniteDegree)
    (bound : ∀ i, ∀ s : 𝓞 F, t i * b i ≤ L(i,s)) :
    MeetsRates P W a u t b Ψ := by
  refine ⟨finite,fun _ => Ψ.degree,fun i => Eventually.frequently (Eventually.of_forall ?_)⟩
  intro n
  rw [parabolicDegree,mass,mul_assoc]
  refine sub_le_sub ?_ le_rfl
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  exact Finset.sum_le_sum fun j _ => bound i (u i (n+j))

variable (full : A.HasFullNorm (fun _ => θ) W) (support : ∀ i k, (a i k).IsSupportedIn θ)
  (chain : ∀ i, P.IsChain Interlaced (a i)) (pos : ∀ i, 0 < t i)
  (small : ∀ i, P.HasSmallGaps (t i • a i)) (finite : Ψ.HasFiniteDegree)

include full support chain pos small finite in
/-- The block constraints force the individual lower bounds even
at centres that do not occur in any block. -/
theorem rates_iff_pointwise (u : I → ℕ ↪ 𝓞 F) :
    MeetsRates P W a u t b Ψ ↔ ∀ i, ∀ s : 𝓞 F, t i * b i ≤ L(i,s) := by
  refine ⟨fun h i s => ?_,rates_of_pointwise u finite⟩
  obtain ⟨Ω,⟨meets,norm,_⟩,_⟩ := polynomial_curve full (support i) (chain i)
  have samples (j : ℕ) : A.HasFullNorm (a i) (P.chart (u i j) ∘ W) :=
    (full.chart_comp _).of_isSupportedIn (support i)
  have lower := h.pairing i samples (pos i) (small i) meets norm.le
  have localLe := (taylor_pairing full (support i) (chain i) meets norm (small i) finite).1 s
  exact (mul_le_mul_of_nonneg_left lower (t i).coe_nonneg).trans localLe

include full support chain pos small finite in
/-- An arbitrary infinite set of centres per profile suffices.
No relation between those sets and the blocks is necessary. -/
theorem rates_iff_frequent (u : I → ℕ ↪ 𝓞 F) :
    MeetsRates P W a u t b Ψ ↔ ∀ i, ∃ᶠ s : 𝓞 F in cofinite, t i * b i ≤ L(i,s) := by
  rw [rates_iff_pointwise full support chain pos small finite]
  refine ⟨fun h i => (Eventually.of_forall (h i)).frequently,fun h i s => ?_⟩
  obtain ⟨Ω,⟨meets,norm,_⟩,_⟩ := polynomial_curve full (support i) (chain i)
  obtain ⟨lower,lim⟩ := taylor_pairing full (support i) (chain i) meets norm (small i) finite
  exact (le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds lim (h i)).trans (lower s)

end JetGeometry
