import TaylorPairing
import FibreProducts

/-!
# Testing against a constant filtration

A supported Taylor curve gives a summable excess in each fixed
direction. Freeze a second curve at one centre. The global pairing
uses the opposite order of its coefficients. Only the original
centre can have a different value.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration FiltrationCone CatZeroCone
open ModP DigitProfile SpectralMeasure Discrete Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}
  {P : PolynomialCoords κ} {a b : κ → DigitProfile} {θ : DigitProfile}
  {W : SampleSpace → κ → 𝓞 F} {Ω Ψ : LimitBundleFiltration A}

local notation "tests" c:max =>
  (fun q y v => IsLocalDegreeCondition (A := A) P c W q v y)
local notation "At" Y:max s:max => LimitBundleFiltration.fibre Y (OnePoint.map (algebraMap (𝓞 F) F) s)

/-- Each fixed direction gives a nonnegative summable difference
between the fibre pairing and the constant pairing. -/
theorem fibre_limit (full : A.HasFullNorm (fun _ => θ) W)
    (support : ∀ k, (a k).IsSupportedIn θ) (chain : P.IsChain Interlaced a)
    (meets : Ω.MeetsConditions (tests a) (P.orbitDegreeBound a))
    (norm : ‖Ω‖ = profileNorm a) (z : A) :
    Summable (fun s : 𝓞 F => ⟪Ω.fibre (s : F),z⟫ - ⟪Ω,const z⟫) ∧
    Tendsto (fun s : 𝓞 F => ⟪Ω.fibre (s : F),z⟫) cofinite (𝓝 ⟪Ω,const z⟫) := by
  have degree := supported_degree full support chain meets norm.le
  have fibres (s : 𝓞 F) : Ω.fibre (s : F) = A.digitPoint a (P.chart s ∘ W) :=
    all_fibres (s := .some s) meets norm.le degree ((full.chart_comp _).of_isSupportedIn support)
  obtain ⟨t,pos,gaps⟩ := P.exists_hasSmallGaps (full.of_isSupportedIn support).isCompactlySupported
  have sum := (taylor_local_error (t := fun _ => t) full support chain meets norm
    (fun _ => gaps) (hasFiniteDegree_const z)).2
  have nz : (t : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  have value : Summable (fun s : 𝓞 F => ⟪Ω.fibre (s : F),z⟫ - ⟪Ω,const z⟫) := by
    simpa only [localParabolicDegree_const,CatZeroCone.inner_smul_left,
      CatZeroCone.inner_comm (const z) Ω,← mul_sub,inv_mul_cancel_left₀ nz,fibres]
      using sum.mul_left (t : ℝ)⁻¹
  exact ⟨value,by simpa using value.tendsto_cofinite_zero.add_const ⟪Ω,const z⟫⟩

/-- Freeze a second Taylor curve at any integral centre or infinity.
The pairing with that constant uses reversed weights at every order. -/
theorem constant_fibre_pairing (full : A.HasFullNorm (fun _ => θ) W)
    (support : ∀ k, (a k).IsSupportedIn θ) (support' : ∀ k, (b k).IsSupportedIn θ)
    (chain : P.IsChain Interlaced a) (chain' : P.IsChain Interlaced b)
    (meets : Ω.MeetsConditions (tests a) (P.orbitDegreeBound a))
    (norm : ‖Ω‖ = profileNorm a)
    (fibres' : ∀ v : OnePoint (𝓞 F), At Ψ v = A.digitPoint b (P.chart v ∘ W))
    (v : OnePoint (𝓞 F)) :
    ⟪Ω,const (At Ψ v)⟫ = profileInner a (b ∘ P.rev) := by
  classical
  have degree := supported_degree full support chain meets norm.le
  have fibres (s : OnePoint (𝓞 F)) : At Ω s = A.digitPoint a (P.chart s ∘ W) :=
    all_fibres meets norm.le degree ((full.chart_comp _).of_isSupportedIn support)
  have avoid : ∀ᶠ s : 𝓞 F in cofinite, (s : OnePoint (𝓞 F)) ≠ v :=
    OnePoint.coe_injective.tendsto_cofinite.eventually (eventually_cofinite_ne v)
  refine tendsto_nhds_unique (fibre_limit full support chain meets norm (At Ψ v)).2
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [avoid] with s ne
  exact ((fibre_products full support support' chain chain' fibres fibres' s v).trans
    (ite_eq_right ne)).symm

end JetGeometry
