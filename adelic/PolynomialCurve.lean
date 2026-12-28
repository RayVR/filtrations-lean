import TaylorDegree
import TaylorFamily

/-!
# Polynomial curves under a common full-norm profile

The hypothesis on the profile is that of the public linear
pencil construction. Every order is allowed. A suitable pole
is automatic because the support has a finite upper endpoint.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration FiltrationCone CatZeroCone
open Discrete ModP DigitProfile SpectralMeasure
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}
  {P : PolynomialCoords κ} {a : κ → DigitProfile} {θ : DigitProfile}
  {W : SampleSpace → κ → 𝓞 F} {Ω : LimitBundleFiltration A}

local notation "T" => (fun q y b => IsLocalDegreeCondition (A := A) P a W q b y)
local notation "Δ" => P.orbitDegreeBound a
local notation "ρ" => profileNorm a

/-- Enlarge the common upper profile by a scalar. It then bounds
the original weights and the weights that balance the degree. -/
theorem supplies_pole (P : PolynomialCoords κ) (full : A.HasFullNorm (fun _ => θ) W)
    (support : ∀ k, (a k).IsSupportedIn θ) :
    ∃ (C : κ → DigitProfile) (γ : DigitProfile), A.HasFullNorm (fun _ => γ) W ∧
      (∀ k, a k ≤ γ) ∧ (∀ k, C k ≤ γ) ∧ P.IsDegreeBalancedBy a C := by
  obtain @⟨n,l,h,_,inside⟩ := (full.of_isSupportedIn support).isCompactlySupported
  obtain ⟨r,bound⟩ := exists_le_smul_of_isSupportedIn support
  let ω := h.toNNReal • θ
  let C (k) := (P.order k : ℝ≥0) • ω
  let m := r + (P.r : ℝ≥0) * h.toNNReal
  refine ⟨C,m • θ,full.of_le_smul (c := m) (fun _ => le_rfl),?_,?_,ω,0,?_,?_⟩
  · intro k
    have small : r • θ ≤ m • θ :=
      smul_le_smul_of_nonneg_right (show r ≤ m from le_self_add) zero_le
    exact (bound k).trans small
  · intro k
    have ord : P.order k ≤ P.r := (P.coord.symm k).2.is_le
    have mul : (P.order k : ℝ≥0) * h.toNNReal ≤ m :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast ord) zero_le).trans le_add_self
    unfold C ω
    rw [smul_smul]
    exact smul_le_smul_of_nonneg_right mul zero_le
  · intro k j μ nz
    have hi := ((inside k).mem_box nz).2.2
    have le : μ ≤ (h.toNNReal : ℝ) := hi.trans (Real.le_coe_toNNReal h)
    simpa [ω,support k nz] using le
  intro x
  simp [C]

/-- Under the support hypothesis the upper bound on degree is
the exact geometric degree. -/
theorem supported_degree (full : A.HasFullNorm (fun _ => θ) W)
    (support : ∀ k, (a k).IsSupportedIn θ) (chain : P.IsChain Interlaced a)
    (meets : Ω.MeetsConditions T Δ) (short : ‖Ω‖ ≤ ρ) :
    Ω.degree = Δ := by
  obtain ⟨C,γ,large,le,cle,bal⟩ := supplies_pole P full support
  exact taylor_degree large le cle chain bal meets short

/-- The global filtration of the Taylor weights is unique. Its
degree and all its fibres at integral points and infinity are exact.
At every point it attains each specified lower bound on local
parabolic degree. -/
theorem polynomial_curve (full : A.HasFullNorm (fun _ => θ) W)
    (support : ∀ k, (a k).IsSupportedIn θ) (chain : P.IsChain Interlaced a) :
    ∃! ξ : LimitBundleFiltration A,
      ξ.MeetsConditions T Δ ∧ ‖ξ‖ = ρ ∧ ξ.degree = Δ ∧
      (∀ s : OnePoint (𝓞 F), ξ.fibre (s.map (algebraMap _ F)) =
        A.digitPoint a (P.chart s ∘ W)) ∧
      ∀ s y b, T s y b → b ≤ localParabolicDegree (s.map (algebraMap _ F)) y ξ := by
  let q : ℕ ↪ 𝓞 F := ⟨Nat.cast,Nat.cast_injective⟩
  have all (s : OnePoint (𝓞 F)) : A.HasFullNorm a (P.chart s ∘ W) :=
    (full.chart_comp _).of_isSupportedIn support
  have many (j) := all (q j)
  have unique := unique_curve (s := q) many chain
  obtain ⟨ξ,h,le⟩ := unique.exists
  have norm := taylor_norm (s := q) many chain h le
  have deg := supported_degree full support chain h le
  exact ⟨ξ,⟨h,norm,deg,fun s => all_fibres h le deg (all s),
    fun _ _ _ => exact_contact h deg⟩,fun _ other => unique.unique
      ⟨other.1,other.2.1.le⟩ ⟨h,le⟩⟩

end JetGeometry
