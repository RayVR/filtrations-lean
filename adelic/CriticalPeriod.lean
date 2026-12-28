import PublicPencil
import New.Lift.Residue.OneDigit

/-!
# The endpoint in the count over the residue field

The strict ratio bound in the narrow pencil argument need not
hold at the endpoint. For a one-digit extension, lower the
weight at infinity by a factor of 1 + ε. The quadratic estimate
of IsOneDigitExtension makes the error after the count linear
in ε, for the same curve and the same prime.
-/

noncomputable section
open NumberField IsDedekindDomain ParabolicBundle LimitBundleFiltration
open FiltrationCone CatZeroCone Discrete ModP DigitProfile SpectralMeasure
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω : LimitBundleFiltration A} {a c : Unit → DigitProfile}
  {r : ℕ} {lo : ℝ≥0} {𝔭 : HeightOneSpectrum (𝓞 F)}
  {T : OnePoint (𝓞 F) → A → ℝ → Prop} {y x : A} {z : Fin 𝔭.p → A}
  {b : ℝ} {u : 𝓞 F}

local notation "Δ" => PolynomialCoords.orbitDegreeBound (Sum.elim a c) (linearPolynomialCoords Unit)
local notation "redΩ" => (𝔭.redBundleFiltration Ω)

/-- A one-digit extension attains each of its lower bounds in
the reduced curve, even when its gaps fill the entire period.
The hypotheses specify the tests at the p+1 rational residues
and an upper bound for pairs of reduced inner products. -/
theorem endpoint_contacts (h : IsOneDigitExtension 𝔭.p r lo a c)
    (meets : Ω.MeetsConditions T Δ)
    (pole : ∀ t : ℝ≥0, T .infty (t • y) (t * profileMass c + h.gapWeight t))
    (line : ∀ w : Fin 𝔭.p, T (w : 𝓞 F) (lo • z w) (lo * profileMass a))
    (cap : ∀ w s, let f := (redΩ).fibre s
      ⟪f,𝔭.red (z w)⟫ + ⟪f,𝔭.red y⟫ ≤ profileMass a + profileMass c)
    (test : T u x b) :
    b ≤ localParabolicDegree (𝔭.toResidue u) (𝔭.red x) redΩ := by
  let l := localParabolicDegree (𝔭.toResidue u) (𝔭.red x) redΩ
  have lp := h.lo_pos
  have pp := 𝔭.prime_p.pos
  have calcBound (ε : ℝ≥0) (pos : 0 < ε) :
      b ≤ l + lo * 𝔭.p * (r + 1 : ℝ) * ε := by
    let t := lo / (1+ε)
    have tp : 0 < t := by unfold t; positivity
    have eq : lo = (1+ε)*t := by unfold t; field
    have lt : t < lo := eq ▸ lt_mul_left tp (lt_add_of_pos_right _ pos)
    have cmp := meets.le_localParabolicDegree lt (pole (𝔭.p*t)) line cap test
    have quadratic := h.orbitDegreeBound_le_gapWeight_add
      (t := 𝔭.p*t) (θ := ε) (by positivity) (by rw [eq,mul_left_comm])
    have diff : (lo : ℝ) - t = ε * t := by
      conv => lhs; rw [eq]
      push_cast
      ring
    refine cmp.trans (add_le_add_right ?_ l)
    rw [div_le_iff₀ (by simpa using lt : (0 : ℝ) < lo - t), diff]
    have gain := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr quadratic) lo.coe_nonneg
    push_cast at gain
    linarith
  by_contra! fail
  have gap : 0 < b - l := sub_pos.mpr fail
  let k := (lo : ℝ) * 𝔭.p * (r + 1 : ℝ)
  have positive : 0 < k := by unfold k; positivity
  let ε : ℝ≥0 := ⟨(b-l)/(2*k), by positivity⟩
  have small : k * ε = (b-l)/2 := by change k * ((b-l)/(2*k)) = _; field
  have ep : 0 < ε := NNReal.coe_pos.mp (by change 0 < (b-l)/(2*k); positivity)
  have bound : b ≤ l + k * ε := calcBound ε ep
  linarith

end JetGeometry
