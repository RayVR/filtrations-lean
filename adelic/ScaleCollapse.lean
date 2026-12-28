import ScaledTaylor
import ReductionSum

/-!
# A nonunit change of scale consumes the full degree

Start from a good reduction, in the sense that the reduction
attains the degree allowance. Change the coefficient of T^i
by c^(r−i), where c is nonzero with residue zero. The new
curve has reduced degree zero.
-/

noncomputable section
open NumberField IsDedekindDomain ModP SpectralMeasure DigitProfile FiltrationCone
open ParabolicBundle LimitBundleFiltration CatZeroCone Discrete

namespace JetGeometry

variable {κ : Type} [Fintype κ] {P : PolynomialCoords κ}
  {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {W Z : SampleSpace → κ → 𝓞 F} {a : κ → DigitProfile} {θ : DigitProfile}
  {c : 𝓞 F} {Ω Ψ : LimitBundleFiltration A}
  (𝔭 : HeightOneSpectrum (𝓞 F))

local notation "T" V:max => (fun q y b => IsLocalDegreeCondition (A := A) P a V q b y)
local notation "Δ" => P.orbitDegreeBound a

/-- The degree vanishes in the second chart in every polynomial
degree. Good reduction of the first chart is the only condition
on the prime apart from the divisibility of c. -/
theorem scaled_zero (nz : c ≠ 0) (vanish : 𝔭.toResidue c = 0)
    (eq : ∀ o i, Z o i = W o i * c ^ P.order (P.rev i))
    (full : A.HasFullNorm (fun _ => θ) W) (support : ∀ k, (a k).IsSupportedIn θ)
    (chain : P.IsChain Interlaced a)
    (left : Ω.MeetsConditions (T W) Δ) (right : Ψ.MeetsConditions (T Z) Δ)
    (short : ‖Ω‖ ≤ profileNorm a) (short' : ‖Ψ‖ ≤ profileNorm a)
    (good : Ω.degree ≤ (𝔭.redBundleFiltration Ω).degree) :
    (𝔭.redBundleFiltration Ψ).degree = 0 := by
  have nonzero := RingOfIntegers.coe_ne_zero_iff.mpr nz
  have balance := reduction_sum 𝔭 nonzero vanish right.finite
  rw [scale_taylor nonzero eq full support chain left right short short'] at balance
  have deg := supported_degree full support chain left short
  exact le_antisymm (by linarith [right.degree_le]) (degree_nonneg _)

end JetGeometry
