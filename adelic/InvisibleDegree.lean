import EscapingScales
import SameDistances

/-!
# Positive degree invisible to all fixed discs

The degree on every fixed disc at every finite prime can
vanish while the original degree is positive. This concerns
the full limit cone. The output need not be a polynomial
curve with a fixed tuple of coefficients.
-/
open NumberField IsDedekindDomain Filter Topology ParabolicBundle
open LimitBundleFiltration FiltrationCone CatZeroCone CatZeroCone.Ultralimit
open IsDedekindDomain.HeightOneSpectrum
open scoped NNReal

open BundleFiltration MetricLatticeHom
namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] (𝔭 : HeightOneSpectrum (𝓞 F))

local notation "ν" => 𝔭.valuation F
local notation "σ₀" => 𝔭.toResidue
local notation "incl" => algebraMap (𝓞 F) F

variable {A : FiltrationCone F} {Ω : LimitBundleFiltration A}

/-- A varying dilation can hide the degree from every fixed affine chart
at every finite prime. The geometric degree and both marked fibres remain. -/
theorem escape (finite : Ω.HasFiniteDegree) :
    ∃ c : ℕ → Fˣ, let Ψ := varying (fun n => scaleLine _ (c n).ne_zero) Ω
    Ψ.HasFiniteDegree ∧ Ψ.degree = Ω.degree ∧ ‖Ψ‖ = ‖Ω‖ ∧
    Ψ.limitFibre (.some 0) = Ω.limitFibre (.some 0) ∧
    Ψ.limitFibre .infty = Ω.limitFibre .infty ∧
    varying (fun n => affineLine 0 _ (inv_ne_zero (c n).ne_zero)) Ψ = Ω ∧
    ∀ (P : HeightOneSpectrum (𝓞 F)) (a b : F) (nb : b ≠ 0),
      (P.redBundleFiltration (Ψ.pullback (affineLine a b nb))).DegreeLE 0 := by
  obtain ⟨ξ,_,rep,_,bound⟩ := finite.degreeLE
  obtain ⟨c,hc⟩ := escaping_scales A ξ fun n => (bound n).1
  obtain ⟨fin,deg,norm,zero,inf⟩ := varying_dilation (fun n => (c n : F))
    (fun n => (c n).ne_zero) finite
  refine ⟨c,fin,deg,norm,zero,inf,?_,fun P a b nb => ?_⟩
  · apply varying_inverse _ _ _ finite
    intro n
    filter_upwards [eventually_cofinite_ne OnePoint.infty] with s ne
    cases s with
    | infty => exact (ne rfl).elim
    | coe t => simp
  let r := A.reductionAt P
  let f (n) := scaleLine _ (c n).ne_zero
  let g := affineLine a b nb
  have scaled := represents_varying f rep
  have chart := represents_mapUltralimit (Subbundle.pullback g) scaled
  exact ⟨_,_,represents_mapUltralimit r.subbundleHom chart,
    (hc P a b nb).mono_left Nat.hyperfilter_le_atTop,
    fun n => ⟨r.hasFiniteDegreeSteps_map_subbundleHom
      (((bound n).1.pullback (f n)).pullback g),le_rfl⟩⟩

/-- The phenomenon occurs over every number field. Start from a degree p−1
pencil with good reduction at the chosen prime. The dilated limit still
separates zero and infinity by squared distance 2 log p. -/
theorem invisible_degree :
    ∃ (A : FiltrationCone F) (Ω Ψ : LimitBundleFiltration A),
      Ω.HasFiniteDegree ∧ Ψ.HasFiniteDegree ∧
      (𝔭.redBundleFiltration Ω).degree = Ω.degree ∧
      Ψ.degree = Ω.degree ∧ Ψ.degree = (𝔭.p : ℝ)-1 ∧ 0 < Ψ.degree ∧
      ‖Ψ‖ = ‖Ω‖ ∧ Ψ.limitFibre (.some 0) = Ω.limitFibre (.some 0) ∧
      Ψ.limitFibre .infty = Ω.limitFibre .infty ∧
      dist (Ψ.limitFibre (.some 0)) (Ψ.limitFibre .infty) ^ 2 = 2 * Real.log 𝔭.p ∧
      ∀ (P : HeightOneSpectrum (𝓞 F)) (a b : F) (nb : b ≠ 0),
        (P.redBundleFiltration (Ψ.pullback (affineLine a b nb))).degree = 0 := by
  obtain ⟨A,_,_,Ω,_,_,_,curve,_,deg,_,distances,good,_⟩ := same_distances 𝔭
  have finite := curve.toMeetsConditions.finite
  obtain ⟨c,fin,d,norm,zero,inf,_,vanish⟩ := escape finite
  have pos : (1 : ℝ) < 𝔭.p := by exact_mod_cast 𝔭.prime_p.one_lt
  refine ⟨A,Ω,varying (fun n => scaleLine _ (c n).ne_zero) Ω,finite,fin,good,d,
    d.trans deg,lt_of_lt_of_eq (sub_pos.mpr pos) (d.trans deg).symm,norm,zero,inf,?_,
    fun P a b nb => (vanish P a b nb).degree_le.antisymm (degree_nonneg _)⟩
  rw [zero,inf]
  have h := (distances (.some 0) .infty (by simp)).1
  simpa [fibre_eq_limitFibre] using! h

end JetGeometry
