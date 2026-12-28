import FractionalContact
import CommonContacts

/-!
# Projective covariance of the Taylor filtration

For a nonsingular integral matrix M substitute M in the tuple
of binary forms. At infinitely many integral parameters its
fractional linear map has a finite value. The two filtrations
have the same sharp tests there, so they agree globally.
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

private theorem avoids_pole {M : Mat} (nz : M.det ≠ 0) :
    ∃ s : ℕ ↪ O, ∀ j, M 1 0 * s j + M 1 1 ≠ 0 := by
  have good : ∀ᶠ n : ℕ in atTop, M 1 0 * (n : O) + M 1 1 ≠ 0 := by
    by_cases h : M 1 0 = 0
    · have unit : M 1 1 ≠ 0 := fun k => nz (by simp [Matrix.det_fin_two,h,k])
      exact Eventually.of_forall fun _ => by simpa [h] using unit
    have inj : Function.Injective (fun n : ℕ => M 1 0 * (n : O) + M 1 1) :=
      fun _ _ eq => Nat.cast_injective (mul_left_cancel₀ h (add_right_cancel eq))
    rw [← Nat.cofinite_eq_atTop]
    exact inj.tendsto_cofinite.eventually (eventually_cofinite_ne 0)
  obtain ⟨m,hm⟩ := good.exists_forall_of_atTop
  exact ⟨⟨fun n => ((m+n : ℕ) : O),fun _ _ h => Nat.add_left_cancel (Nat.cast_injective h)⟩,
    fun n => hm (m+n) (Nat.le_add_right ..)⟩

/-- A projective change of coordinates preserves the whole Taylor construction.
The determinant need only be nonzero. -/
theorem projective_taylor {M : Mat} (nz : M.det ≠ 0) (G : GL (Fin 2) F) (up : M.map ι₀ = G.val)
    (full : Full W) (support : ∀ k, (a k).IsSupportedIn θ) (chain : P.IsChain Interlaced a)
    (left : Ω.MeetsConditions (Test W) Δ) (right : Ψ.MeetsConditions (Test (sub M)) Δ)
    (short : ‖Ω‖ ≤ ρ) (short' : ‖Ψ‖ ≤ ρ) :
    Ω.pullback (RationalMap.mobius G) = Ψ := by
  classical
  obtain ⟨s,avoid⟩ := avoids_pole nz
  let points := s.trans (Function.Embedding.mk OnePoint.some OnePoint.coe_injective)
  let V := sub M
  let x (j : ℕ) := A.digitPoint a (P.chart (.some (s j)) ∘ V)
  have flat : Full V := form_full P nz full
  have many (j) : A.HasFullNorm a (P.chart (.some (s j)) ∘ V) :=
    (flat.chart_comp _).of_isSupportedIn support
  obtain ⟨r,pos,gap⟩ := P.exists_hasSmallGaps (many 0).isCompactlySupported
  have d := supported_degree flat support chain right short'
  refine common_contacts (s := points) (x := x) pos (fun j => (many j).norm_eq)
    (left.finite.pullback _) right.finite ((norm_pullback ..).trans_le short) short' ?_
    (fun j => exact_contact right d (taylor_test (many j) gap))
  intro j
  let t := M 0 0 * s j + M 0 1
  let b := M 1 0 * s j + M 1 1
  have nb : b ≠ 0 := avoid j
  have same : x j = A.digitPoint a (P.chart (.some t) ∘ sub !![1,0;0,b]) :=
    finite_frame nz (s j) t b rfl rfl nb full chain
  have point : RationalMap.mobius G ((points j).map ι₀) = .some (ι₀ t / ι₀ b) := by
    change RationalMap.mobius G (.some (ι₀ (s j))) = _
    have nonzero : ι₀ b ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr nb
    rw [RationalMap.mobius_apply,OnePoint.smul_some_eq_ite,← up]
    simp only [Matrix.map_apply,← map_mul,← map_add]
    rw [ite_eq_right nonzero]
  rw [same]
  exact ((fraction_contact full support chain left short t b nb).2 r gap).trans
    (contact_preimage point _ Ω)

end JetGeometry
