import PolynomialCurve

/-!
# Specialization to the public pencil of jets

The hypotheses here match those of FiltrationCone.exists_isJetCurve.
The curve in that theorem is unique. Its degree is the orbit
degree bound, and the formula for its fibres includes infinity.
-/

noncomputable section
open NumberField FiltrationCone ParabolicBundle LimitBundleFiltration CatZeroCone
open ModP SpectralMeasure DigitProfile Discrete
open scoped RealInnerProductSpace

namespace JetGeometry

variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}
  {a c : κ → DigitProfile} {W : SampleSpace → κ ⊕ κ → 𝓞 F} {θ : DigitProfile}

local notation "P" => linearPolynomialCoords κ
local notation "profile" => Sum.elim a c

/-- The original linear pencil admits exactly one jet curve.
Every such curve has the predicted geometric degree and the
reversed digit point at infinity. -/
theorem pencil (full : A.HasFullNorm (fun _ => θ) W)
    (inside : ∀ k, (a k).IsSupportedIn θ) (interlaced : ∀ k, Interlaced (a k) (c k)) :
    (∃! Ω : LimitBundleFiltration A, IsJetCurve a c W Ω) ∧
    ∀ Ω : LimitBundleFiltration A, IsJetCurve a c W Ω →
      Ω.degree = (P).orbitDegreeBound profile ∧
      Ω.fibre .infty = A.digitPoint profile (taylorCoordsAt .infty ∘ W) := by
  have support : ∀ k, (profile k).IsSupportedIn θ :=
    Sum.rec inside fun k => (inside k).of_le (interlaced k).le
  have chain : (P).IsChain Interlaced profile := .linear interlaced
  let q : ℕ ↪ 𝓞 F := ⟨Nat.cast,Nat.cast_injective⟩
  have many (j) : A.HasFullNorm profile ((P).chart (q j) ∘ W) :=
    (full.chart_comp _).of_isSupportedIn support
  have unique := unique_curve (s := q) many chain
  constructor
  · obtain ⟨Ω,h⟩ := exists_isJetCurve full inside interlaced
    refine ⟨Ω,h,fun Ψ g => ?_⟩
    exact unique.unique ⟨g.toMeetsConditions,g.norm_eq.le⟩ ⟨h.toMeetsConditions,h.norm_eq.le⟩
  intro Ω h
  have deg := supported_degree full support chain h.toMeetsConditions h.norm_eq.le
  have atInf : A.HasFullNorm profile ((P).chart .infty ∘ W) := h.full .infty
  have fibre := all_fibres (s := .infty) h.toMeetsConditions h.norm_eq.le deg atInf
  rw [OnePoint.map_infty] at fibre
  exact ⟨deg,fibre⟩

end JetGeometry
