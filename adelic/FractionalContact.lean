import FormFrames

/-!
# Taylor data at an arbitrary fraction in the number field

For a parameter t/d with d nonzero use the integral substitution
F(X,dY) at t. A pullback by multiplication by d returns the
original filtration. Both the fibre and the sharp local contact
then have a formula at t/d.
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

/-- A condition on a flag passes to a preimage with multiplicity at least one. -/
theorem contact_preimage {s t : OnePoint F} {φ : RationalMap F} (atPoint : φ s = t)
    (z : A) (ξ : LimitBundleFiltration A) :
    localParabolicDegree t z ξ ≤ localParabolicDegree s z (ξ.pullback φ) := by
  have h := mul_localParabolicDegree_le_pullback s z ξ (c := 1) (φ := φ) (t := t)
    (by simpa only [Nat.cast_one] using RationalMap.apply_eq_iff_one_le_multiplicity.mp atPoint)
  simpa only [Nat.cast_one,one_mul,one_smul] using h

/-- A fraction can use any integral numerator and nonzero integral denominator.
No coprimality assumption is necessary. -/
theorem fraction_contact (full : Full W) (support : ∀ k, (a k).IsSupportedIn θ)
    (chain : P.IsChain Interlaced a) (meets : Ω.MeetsConditions (Test W) Δ) (short : ‖Ω‖ ≤ ρ)
    (t d : O) (nd : d ≠ 0) :
    let y := A.digitPoint a (P.chart (.some t) ∘ sub !![1,0;0,d])
    Ω.fibre (.some (ι₀ t / ι₀ d)) = y ∧
    ∀ r : ℝ≥0, P.HasSmallGaps (r • a) →
      r * ρ^2 ≤ localParabolicDegree (.some (ι₀ t / ι₀ d)) (r • y) Ω := by
  let D : Mat := !![1,0;0,d]
  let V := sub D
  let y := A.digitPoint a (P.chart (.some t) ∘ V)
  have flat : Full V := form_full P (M := D) (by simp [D,Matrix.det_fin_two,nd]) full
  obtain ⟨Λ,h,norm,_,value,test⟩ := (polynomial_curve flat support chain).exists
  have det : ι₀ d ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr nd
  have eq (o i) : V o i = W o i * d ^ P.order (P.rev i) := by
    simp [V,D,P.formAction_diagonal,Matrix.vecMul_diagonal]
  have identity := scale_taylor det eq full support chain meets h short norm.le
  have point : scaleLine _ det (.some (ι₀ t / ι₀ d)) = .some (ι₀ t) := by
    rw [scaleLine_finite,mul_div_cancel₀ _ det]
  constructor
  · rw [← identity,fibre_pullback,point]
    exact value (.some t)
  intro r gap
  have hit := taylor_test (((flat.chart_comp (.some t)).of_isSupportedIn support)) gap
  refine (test (.some t) _ _ hit).trans ?_
  exact (contact_preimage point (r • y) Λ).trans_eq
    (congrArg (localParabolicDegree _ (r • y)) identity)

end JetGeometry
