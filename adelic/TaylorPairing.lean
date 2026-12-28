import LocalPairing
import PolynomialCurve

/-!
# A pointwise formula for the Taylor pairing

For a supported profile, measure one competitor at a time.
The local parabolic degree exceeds the weighted global pairing
by a nonnegative error. The sum of all these errors is finite.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration FiltrationCone CatZeroCone
open ModP DigitProfile SpectralMeasure Discrete Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}
  {P : PolynomialCoords κ} {a : κ → DigitProfile} {θ : DigitProfile}
  {W : SampleSpace → κ → 𝓞 F} {Ω Ψ : LimitBundleFiltration A}

local notation "T" => (fun q y b => IsLocalDegreeCondition (A := A) P a W q b y)
local notation "Δ" => P.orbitDegreeBound a
local notation "X" s:max => A.digitPoint a (P.chart (s : 𝓞 F) ∘ W)
local notation "L(" s ", " c ")" =>
  localParabolicDegree ((s : F) : OnePoint F) (c • X s) Ψ

/-- The degree and the test at infinity use a common upper profile. -/
theorem supported_pole_contact (full : A.HasFullNorm (fun _ => θ) W)
    (support : ∀ k, (a k).IsSupportedIn θ) (chain : P.IsChain Interlaced a)
    (meets : Ω.MeetsConditions T Δ) (norm : ‖Ω‖ = profileNorm a) :
    Ω.degree = Δ ∧ ∃ (u : A) (b : ℝ), T .infty u b ∧ Δ + ⟪Ω,const u⟫ ≤ b := by
  obtain ⟨C,γ,large,le,cle,bal⟩ := supplies_pole P full support
  have degree := taylor_degree large le cle chain bal meets norm.le
  have pole := large.of_le cle
  have test := pole_test (large.of_le le).isCompactlySupported bal pole.isCompactlySupported
    pole.absorbsTranslation
  refine ⟨degree,A.digitPoint C W,_,test,add_le_add_right ?_ _⟩
  have upper := inner_const_le_inner_fibre Ω ((0 : 𝓞 F) : F) (A.digitPoint C W)
  have eq : Ω.fibre ((0 : 𝓞 F) : F) = X (0 : 𝓞 F) :=
    all_fibres (s := .some (0 : 𝓞 F)) meets norm.le degree ((large.chart_comp _).of_le le)
  have zero : P.chart (.some (0 : 𝓞 F)) ∘ W = W := by funext x; exact P.chart_zero _
  rw [eq,zero,large.inner_digitPoint_of_le le cle] at upper
  exact upper


/-- Even the scale can change with the centre, provided each
scaled profile satisfies the gap bound. -/
theorem taylor_local_error (full : A.HasFullNorm (fun _ => θ) W)
    (support : ∀ k, (a k).IsSupportedIn θ) (chain : P.IsChain Interlaced a)
    (meets : Ω.MeetsConditions T Δ) (norm : ‖Ω‖ = profileNorm a)
    {t : 𝓞 F → ℝ≥0} (small : ∀ s, P.HasSmallGaps (t s • a))
    (finite : Ψ.HasFiniteDegree) :
    (∀ s : 𝓞 F, t s * ⟪Ψ,Ω⟫ ≤ L(s,t s)) ∧
    Summable (fun s : 𝓞 F => L(s,t s) - t s * ⟪Ψ,Ω⟫) := by
  obtain ⟨degree,u,b,test,pay⟩ := supported_pole_contact full support chain meets norm
  have all (s : 𝓞 F) : A.HasFullNorm a (P.chart s ∘ W) :=
    (full.chart_comp _).of_isSupportedIn support
  have size (s : 𝓞 F) : ‖X s‖ = ‖Ω‖ := (all s).norm_eq.trans norm.symm
  have ok (s : 𝓞 F) : IsLocalDegreeCondition P a W s (t s * ‖Ω‖^2) (t s • X s) := by
    rw [norm]
    exact taylor_test (all s) (small s)
  have e := summable_local_error (x := fun s => X s) (t := t)
    meets degree test pay size (by with_reducible exact ok) finite
  exact ⟨e.1,e.2.1⟩

/-- At a fixed scale, a single observation tends to the global
pairing outside finite sets of centres. -/
theorem taylor_pairing (full : A.HasFullNorm (fun _ => θ) W)
    (support : ∀ k, (a k).IsSupportedIn θ) (chain : P.IsChain Interlaced a)
    (meets : Ω.MeetsConditions T Δ) (norm : ‖Ω‖ = profileNorm a)
    {t : ℝ≥0} (small : P.HasSmallGaps (t • a)) (finite : Ψ.HasFiniteDegree) :
    (∀ s : 𝓞 F, t * ⟪Ψ,Ω⟫ ≤ L(s,t)) ∧
    Tendsto (fun s : 𝓞 F => L(s,t)) cofinite (𝓝 (t * ⟪Ψ,Ω⟫)) := by
  obtain ⟨le,sum⟩ := taylor_local_error (t := fun _ => t) full support chain meets norm
    (fun _ => small) finite
  exact ⟨le,by simpa using sum.tendsto_cofinite_zero.add_const (t * ⟪Ψ,Ω⟫)⟩

end JetGeometry
