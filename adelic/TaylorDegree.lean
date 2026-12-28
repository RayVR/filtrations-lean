import TaylorRay
import OppositeCharts
import TwoPoles

/-!
# Exact geometric degree and the fibre at infinity

A common full-norm profile for the coefficients supplies two
balancing tests. The first is at infinity. Reverse the coefficients
to obtain the second at zero. The Taylor expansion at one gives
the required bound on its pairing with the global filtration.
The two tests force equality in the geometric degree bound.
Consequently every admissible local condition holds individually.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration FiltrationCone CatZeroCone
open Discrete ModP DigitProfile SpectralMeasure
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}
  {P : PolynomialCoords κ} {a C : κ → DigitProfile} {γ : DigitProfile}
  {W : SampleSpace → κ → 𝓞 F} {Ω : LimitBundleFiltration A}

local notation "T" => (fun q y b => IsLocalDegreeCondition (A := A) P a W q b y)
local notation "Δ" => P.orbitDegreeBound a
local notation "back" => (P.chart (OnePoint.infty : OnePoint (𝓞 F)) ∘ W)
local notation "ρ" => profileNorm a

/-- Reverse the coefficients. The pole test for the new family
becomes a test at zero for the original family. -/
private theorem zero_test (compact : IsCompactlySupported a)
    (bal : P.IsDegreeBalancedBy a C) (full : A.HasFullNorm C back) :
    IsLocalDegreeCondition P a W (0 : 𝓞 F) (Δ + profileInner a C) (A.digitPoint C back) := by
  have rev : P.chart (.infty : OnePoint (𝓞 F)) ∘ back = P.chart (.some (0 : 𝓞 F)) ∘ W := by
    funext x i
    simp [PolynomialCoords.chart_zero]
  have pole := pole_test compact bal full.isCompactlySupported full.absorbsTranslation
  unfold IsLocalDegreeCondition at pole ⊢
  rwa [rev] at pole

/-- Exact geometric degree for any number of polynomials and
any finite order. No restriction on the size of the gaps in a
is necessary. -/
theorem taylor_degree (full : A.HasFullNorm (fun _ => γ) W)
    (le : ∀ k, a k ≤ γ) (cle : ∀ k, C k ≤ γ)
    (chain : P.IsChain Interlaced a) (bal : P.IsDegreeBalancedBy a C)
    (meets : Ω.MeetsConditions T Δ) (short : ‖Ω‖ ≤ ρ) :
    Ω.degree = Δ := by
  let s : ℕ ↪ 𝓞 F := ⟨Nat.cast,Nat.cast_injective⟩
  have all (v : 𝓞 F) : A.HasFullNorm a (P.chart v ∘ W) :=
    (full.chart_comp _).of_le le
  have many (j) := all (s j)
  have compact := (all 0).isCompactlySupported
  have first : A.HasFullNorm C W := full.of_le cle
  have second : A.HasFullNorm C back := (full.chart_comp _).of_le cle
  have inf := pole_test compact bal first.isCompactlySupported first.absorbsTranslation
  have zero := zero_test compact bal second
  have apart : OnePoint.infty ≠ ((0 : 𝓞 F) : OnePoint (𝓞 F)) := by simp
  refine degree_of_two_poles meets apart inf zero ?_ ?_
  · have h : ⟪Ω,const (A.digitPoint C W)⟫ ≤ profileInner a C := by
      grw [inner_const_le_inner_fibre Ω (0 : F)]
      have atZero := taylor_fibre (s := s) many chain meets short (all 0)
      have eq : P.chart (.some (0 : 𝓞 F)) ∘ W = W := by funext x; exact P.chart_zero _
      rw [eq] at atZero
      simpa using atZero.symm ▸ (full.inner_digitPoint_of_le le cle).le
    exact add_le_add_right h _
  have h : ⟪Ω,const (A.digitPoint C back)⟫ ≤ profileInner a C := by
    have bound := inner_const_le_inner_fibre Ω ((1 : 𝓞 F) : F) (A.digitPoint C back)
    rw [taylor_fibre (s := s) many chain meets short (all 1),
      opposite_pairing full le cle chain bal.rises] at bound
    exact bound
  exact add_le_add_right h _

/-- At the exact degree there is no loss at an individual point. -/
theorem exact_contact (meets : Ω.MeetsConditions T Δ) (degree : Ω.degree = Δ)
    {s : OnePoint (𝓞 F)} {y : A} {b : ℝ} (test : IsLocalDegreeCondition P a W s b y) :
    b ≤ localParabolicDegree (s.map (algebraMap _ F)) y Ω := by
  have h := meets.sub_le test
  rw [degree] at h
  exact (sub_le_sub_iff_right _).mp h

/-- The fibre formula also holds at infinity, where the Taylor
chart reverses the coefficients. -/
theorem all_fibres (meets : Ω.MeetsConditions T Δ) (short : ‖Ω‖ ≤ ρ)
    (degree : Ω.degree = Δ) {s : OnePoint (𝓞 F)}
    (full : A.HasFullNorm a (P.chart s ∘ W)) :
    Ω.fibre (s.map (algebraMap _ F)) = A.digitPoint a (P.chart s ∘ W) := by
  obtain ⟨r,pos,gaps⟩ := P.exists_hasSmallGaps full.isCompactlySupported
  let y := A.digitPoint a (P.chart s ∘ W)
  have test : IsLocalDegreeCondition P a W s (r * ρ^2) (r • y) := by
    unfold y
    rw [← digitPoint_smul,profileNorm_sq,← profileInner_smul_right]
    exact (full.of_le_smul fun _ => le_rfl).isLocalDegreeCondition_digitPoint gaps
  have h := (exact_contact meets degree test).trans (localParabolicDegree_le_inner_fibre ..)
  rw [CatZeroCone.inner_smul_right] at h
  exact eq_of_norm_le_of_sq_le_inner ((norm_fibre ..).trans_le short) full.norm_eq.le
    (le_of_mul_le_mul_left h (by exact_mod_cast pos))

end JetGeometry
