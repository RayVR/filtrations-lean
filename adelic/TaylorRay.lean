import TaylorCurve
import DegreeAllowance
import New.Lift.FullNorm.Interpolation

/-!
# Weighted interpolation for a global Taylor filtration

Allow independent weights at the nodes. Each scaled profile
must have small gaps. Only the total scalar affects the global
filtration. The target can itself carry one of the weights.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration FiltrationCone
open CatZeroCone Discrete ModP DigitProfile SpectralMeasure
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F κ I : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}
  {P : PolynomialCoords κ} {a C : κ → DigitProfile} {W : SampleSpace → κ → 𝓞 F}
  {s : ℕ ↪ 𝓞 F} {Ω : LimitBundleFiltration A} {u : A}
  {v : 𝓞 F} [Fintype I] {p : I → 𝓞 F} {w : I → ℝ≥0}

local notation "ζ" r:max => A.digitPoint a (P.chart r ∘ W)
local notation "T" => (fun q y b => IsLocalDegreeCondition (A := A) P a W q b y)
local notation "Δ" => P.orbitDegreeBound a
local notation "nodes" => (fun i : Option I => Option.elim i (OnePoint.infty : OnePoint (𝓞 F))
  (fun j => (p j : OnePoint (𝓞 F))))

/-- The reversed Taylor coordinates at infinity pay the degree. -/
theorem pole_test (compact : IsCompactlySupported a) (bal : P.IsDegreeBalancedBy a C)
    (finite : IsCompactlySupported C) (absorbs : A.AbsorbsTranslation C W (A.reduce u)) :
    IsLocalDegreeCondition P a W .infty (Δ + profileInner a C) u := by
  have rev : A.AbsorbsTranslation (C ∘ P.rev) (P.chart .infty ∘ W) (A.reduce u) :=
    absorbs.comp (P.chart .infty).toLinearMap (by simp [Pi.single_apply])
  exact ⟨C ∘ P.rev,_,finite.comp P.rev,rev,
    by simpa using bal.forcesLocalParabolicDegree compact⟩

/-- A single curve works for every placement of the weights, every
choice of the point at infinity that pays for the degree, and every
integral target where the pairing has the required upper bound. -/
theorem weighted_taylor (many : ∀ j, A.HasFullNorm a (P.chart (s j) ∘ W))
    (chain : P.IsChain Interlaced a) (meets : Ω.MeetsConditions T Δ)
    (short : ‖Ω‖ ≤ profileNorm a)
    (bal : P.IsDegreeBalancedBy a C) (finite : IsCompactlySupported C)
    (absorbs : A.AbsorbsTranslation C W (A.reduce u))
    (full : A.HasFullNorm a (P.chart v ∘ W)) (price : ⟪ζ v,u⟫ ≤ profileInner a C)
    (inj : Function.Injective nodes) (samples : ∀ i, A.HasFullNorm a (P.chart (p i) ∘ W))
    (small : ∀ i, P.HasSmallGaps (w i • a)) :
    let m := ∑ i, w i
    let H := hnFiltration (markedPointEmbedding inj) (·.elim u fun i => w i • ζ (p i))
    H = const u ∔ m • Ω ∧ H.fibre (v : F) = u ∔ m • ζ v := by
  have norm := taylor_norm many chain meets short
  have fibre := taylor_fibre many chain meets short full
  have pole := pole_test full.isCompactlySupported bal finite absorbs
  have pay : Δ + ⟪Ω.fibre (v : F),u⟫ ≤ Δ + profileInner a C := by
    rw [fibre]
    exact add_le_add_right price _
  have test (i : I) : T (nodes (some i)) (w i • ζ (p i)) (w i * ‖Ω‖^2) := by
    rw [norm]
    exact taylor_test (samples i) (small i)
  have size (i) : ‖ζ (p i)‖ = ‖Ω‖ := (samples i).norm_eq.trans norm.symm
  have fixed : T (nodes none) u (Δ + profileInner a C) := pole
  have ans := ray_and_fibre meets inj fixed size test pay
  simpa only [fibre] using ans

/-- The orbit degree bound is the least allowance in the numerical
tests when a pole pays the degree at one full-norm centre.
This conclusion does not identify the geometric degree of Ω. -/
theorem optimal_taylor (many : ∀ j, A.HasFullNorm a (P.chart (s j) ∘ W))
    (chain : P.IsChain Interlaced a) (bal : P.IsDegreeBalancedBy a C)
    (finite : IsCompactlySupported C) (absorbs : A.AbsorbsTranslation C W (A.reduce u))
    (full : A.HasFullNorm a (P.chart v ∘ W)) (price : ⟪ζ v,u⟫ ≤ profileInner a C)
    (e : ℝ) : jointBound T (profileNorm a) e ↔ Δ ≤ e := by
  obtain ⟨Ω,⟨meets,short⟩,_⟩ := unique_curve many chain
  have pole := pole_test full.isCompactlySupported bal finite absorbs
  have pay : Δ + ⟪Ω,const u⟫ ≤ Δ + profileInner a C := by
    have le : ⟪Ω,const u⟫ ≤ ⟪Ω.fibre (v : F),u⟫ := inner_const_le_inner_fibre ..
    rw [taylor_fibre many chain meets short full] at le
    exact add_le_add_right (le.trans price) _
  obtain ⟨r,pos,small⟩ := P.exists_hasSmallGaps full.isCompactlySupported
  let q := s.trans (Function.Embedding.mk OnePoint.some OnePoint.coe_injective)
  let x (j : ℕ) := ζ (s j)
  have sizes (j) : ‖x j‖ = profileNorm a := (many j).norm_eq
  have hit (j) : T (q j) (r • x j) (r * profileNorm a ^ 2) :=
    taylor_test (many j) small
  exact least_allowance (s := q) pos sizes hit meets short pole pay e

/-- A common full-norm upper profile supplies both the integral
centres and a pole. No small-gap hypothesis on a is necessary. -/
theorem optimal_under_profile {γ : DigitProfile}
    (constant : A.HasFullNorm (fun _ => γ) W) (le : ∀ k, a k ≤ γ) (cle : ∀ k, C k ≤ γ)
    (chain : P.IsChain Interlaced a) (bal : P.IsDegreeBalancedBy a C) (e : ℝ) :
    jointBound T (profileNorm a) e ↔ Δ ≤ e := by
  let f : ℕ ↪ 𝓞 F := ⟨Nat.cast,Nat.cast_injective⟩
  have all (z : 𝓞 F) : A.HasFullNorm a (P.chart z ∘ W) :=
    (constant.chart_comp _).of_le le
  have atPole : A.HasFullNorm C W := constant.of_le cle
  have move : A.digitPoint C (P.chart (0 : 𝓞 F) ∘ W) = A.digitPoint C W :=
    A.digitPoint_linearMap constant.dependsOnFinite
      (P.chart (.some (0 : 𝓞 F))).isUnit_det'.ne_zero
      (P.le_of_chart_ne_zero (0 : 𝓞 F) bal.rises)
  have product : ⟪ζ (0 : 𝓞 F),A.digitPoint C W⟫ = profileInner a C :=
    move ▸ (constant.chart_comp _).inner_digitPoint_of_le le cle
  exact optimal_taylor (s := f) (fun j => all (f j)) chain bal atPole.isCompactlySupported
    atPole.absorbsTranslation (all 0) product.le e

end JetGeometry
