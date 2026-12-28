import PolynomialCurve
import DiscVariation

/-!
# Specialization of a polynomial curve

The loss in the geometric degree controls two errors. One is
the failure of the fibres to commute with specialization. The
other is the change of a local pairing within a residue disc.
-/

noncomputable section
open NumberField IsDedekindDomain ParabolicBundle LimitBundleFiltration
open FiltrationCone CatZeroCone Discrete ModP DigitProfile SpectralMeasure
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}
  {P : PolynomialCoords κ} {a : κ → DigitProfile} {θ : DigitProfile}
  {W : SampleSpace → κ → 𝓞 F} {Ω : LimitBundleFiltration A}

local notation "T" => (fun q y b => IsLocalDegreeCondition (A := A) P a W q b y)
local notation "Δ" => P.orbitDegreeBound a
local notation "base" z:max => Ω.fibre (OnePoint.map (algebraMap (𝓞 F) F) z)

private theorem scaled_contact (full : A.HasFullNorm (fun _ => θ) W)
    (support : ∀ k, (a k).IsSupportedIn θ)
    (meets : Ω.MeetsConditions T Δ)
    (norm : ‖Ω‖ = profileNorm a) (degree : Ω.degree = Δ)
    (s : OnePoint (𝓞 F)) {r : ℝ≥0} (gap : P.HasSmallGaps (r • a)) :
    T s (r • base s) (r * ‖Ω‖^2) := by
  have site : A.HasFullNorm a (P.chart s ∘ W) :=
    (full.chart_comp _).of_isSupportedIn support
  rw [all_fibres meets norm.le degree site,norm,← digitPoint_smul,
    profileNorm_sq,← profileInner_smul_right]
  exact (site.of_le_smul fun _ => le_rfl).isLocalDegreeCondition_digitPoint gap

variable (𝔭 : HeightOneSpectrum (𝓞 F))

local notation "redΩ" => (𝔭.redBundleFiltration Ω)

/-- The squared errors at different residues share a common bound.
This includes the point at infinity. -/
theorem specialization_budget (full : A.HasFullNorm (fun _ => θ) W)
    (support : ∀ k, (a k).IsSupportedIn θ)
    (chain : P.IsChain Interlaced a) (meets : Ω.MeetsConditions T Δ)
    (norm : ‖Ω‖ = profileNorm a)
    {I : Type} [Fintype I] {s : I → OnePoint (𝓞 F)}
    {w : I → ℝ≥0} (apart : Function.Injective fun i => (s i).map 𝔭.toResidue)
    (gap : ∀ i, P.HasSmallGaps (w i • a)) :
    ∑ i, (w i : ℝ) * dist (𝔭.red (base (s i))) ((redΩ).fibre ((s i).map 𝔭.toResidue))^2 ≤
      2 * (Ω.degree - (redΩ).degree) := by
  have deg := supported_degree full support chain meets norm.le
  rw [deg]
  exact residue_budget 𝔭 (x := fun i => base (s i)) (w := w) meets apart
    (fun i => Ω.norm_fibre _) (fun i => scaled_contact full support meets norm deg _ (gap i))

/-- If the degree does not drop then specialization commutes
with evaluation at every integral point and at infinity. -/
theorem good_reduction (full : A.HasFullNorm (fun _ => θ) W)
    (support : ∀ k, (a k).IsSupportedIn θ)
    (chain : P.IsChain Interlaced a) (meets : Ω.MeetsConditions T Δ)
    (norm : ‖Ω‖ = profileNorm a)
    (kept : Ω.degree ≤ (redΩ).degree) (s : OnePoint (𝓞 F)) :
    (redΩ).fibre (s.map 𝔭.toResidue) = 𝔭.red (base s) := by
  have deg := supported_degree full support chain meets norm.le
  obtain ⟨r,pos,gaps⟩ := P.exists_hasSmallGaps (full.of_isSupportedIn support).isCompactlySupported
  exact specializes 𝔭 pos meets (deg.symm.le.trans kept) (Ω.norm_fibre _)
    (scaled_contact full support meets norm deg s gaps)

/-- The degree loss also controls the pairing of a fixed vector
with the fibres at two congruent centres. -/
theorem pairing_variation (full : A.HasFullNorm (fun _ => θ) W)
    (support : ∀ k, (a k).IsSupportedIn θ)
    (chain : P.IsChain Interlaced a) (meets : Ω.MeetsConditions T Δ)
    (norm : ‖Ω‖ = profileNorm a)
    {s t : 𝓞 F} {r : ℝ≥0} (gap : P.HasSmallGaps (r • a))
    (congr : 𝔭.toResidue s = 𝔭.toResidue t) (η : A) :
    |𝔭.pairing.pair η (r • Ω.fibre (s : F)) - 𝔭.pairing.pair η (r • Ω.fibre (t : F))| ≤
      2 * ‖η‖ * Real.sqrt (2 * (r * (Ω.degree - (redΩ).degree))) := by
  have deg := supported_degree full support chain meets norm.le
  rw [deg]
  exact congruent_error 𝔭 meets (Ω.norm_fibre _) (Ω.norm_fibre _)
    (scaled_contact full support meets norm deg s gap)
    (scaled_contact full support meets norm deg t gap) congr η

end JetGeometry
