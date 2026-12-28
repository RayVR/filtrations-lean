import ProjectiveTaylor
import ReducedFrame

/-!
# The fixed polynomial orbit and its reductions

Suppose a supported Taylor filtration has good reduction at a
prime. Substitute any nonsingular integral matrix G in its forms.
In each projective frame H the degree of the reduction is either
the original degree or zero. The determinant test applies to GH.
The inverse frame always recovers the entire original filtration.
-/
noncomputable section
open NumberField ModP SpectralMeasure DigitProfile FiltrationCone ParabolicBundle
open LimitBundleFiltration CatZeroCone Discrete Matrix Filter Topology
open scoped NNReal RealInnerProductSpace MatrixGroups

namespace JetGeometry

variable {κ F : Type} [Fintype κ] [DecidableEq κ] [Field F] [NumberField F]
  {P : PolynomialCoords κ} {A : FiltrationCone F} {a : κ → DigitProfile}
  {W : SampleSpace → κ → 𝓞 F} {θ : DigitProfile} {Ω Ψ : LimitBundleFiltration A}

local notation "O" => 𝓞 F
local notation "ι₀" => algebraMap (𝓞 F) F
local notation "Mat" => Matrix (Fin 2) (Fin 2) (𝓞 F)
local notation "Full" V:max => A.HasFullNorm (fun _ => θ) V
local notation "sub" M:max => (fun o => W o ᵥ* P.formAction M)
local notation "Test" V:max => (fun q y b => IsLocalDegreeCondition (A := A) P a V q b y)
local notation "Δ" => P.orbitDegreeBound a
local notation "ρ" => profileNorm a

open IsDedekindDomain
variable (𝔭 : HeightOneSpectrum (𝓞 F))

/-- All projective frames of a transformed Taylor filtration have a degree
formula. The transformation can have nonunit determinant. -/
theorem polynomial_orbit {M : Mat} (nz : M.det ≠ 0) (G : GL (Fin 2) F) (up : M.map ι₀ = G.val)
    (full : Full W) (support : ∀ k, (a k).IsSupportedIn θ) (chain : P.IsChain Interlaced a)
    (left : Ω.MeetsConditions (Test W) Δ) (right : Ψ.MeetsConditions (Test (sub M)) Δ)
    (short : ‖Ω‖ ≤ ρ) (short' : ‖Ψ‖ ≤ ρ)
    (good : (𝔭.redBundleFiltration Ω).degree = Ω.degree) :
    Ψ.degree = Δ ∧ Ψ.pullback (RationalMap.mobius G⁻¹) = Ω ∧
    ∀ H : GL (Fin 2) F,
      let D := (𝔭.redBundleFiltration (Ψ.pullback (RationalMap.mobius H))).degree
      (integralFrame 𝔭 (G*H) → D = Δ) ∧ (¬ integralFrame 𝔭 (G*H) → D = 0) := by
  classical
  have d := supported_degree full support chain left short
  have eq := projective_taylor nz G up full support chain left right short short'
  rw [← eq]
  refine ⟨(mobius_degree G left.finite).trans d,
    pullback_inverse _ _ (Eventually.of_forall fun s => by simp) left.finite,fun H => ?_⟩
  have comp (s : OnePoint F) : RationalMap.mobius (G*H) s =
      RationalMap.mobius G (RationalMap.mobius H s) := by simp [mul_smul]
  have change := limit_comp _ _ _ (Eventually.of_forall comp) left.finite
  have test := frame_reduction 𝔭 (G*H) left.finite good
  rw [change,d] at test
  exact test

end JetGeometry
