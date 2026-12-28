import MarkedFrobenius
import TranslatedPencil
import FullFrameTests
import SameDistances

/-!
# A first Frobenius test distinguishes translated pencils

For an odd prime p, mark the line at 0, 1, infinity and
tᵢ = pi−1. Place the same pencil at tᵢ by substitution T−tᵢ.
All translations have the same reduction. Their reduced degrees
agree in every fixed or moving projective frame.
The residue of (tᵢ−tᵢ^p)/p distinguishes the p lifts modulo p².

The test uses the specified lift T ↦ T^p. It does not decide
whether a different lift exists or define a global differential.
-/
noncomputable section
open NumberField IsDedekindDomain ParabolicBundle LimitBundleFiltration FiltrationCone
open CatZeroCone Discrete ModP DigitProfile SpectralMeasure Matrix Filter
open scoped NNReal RealInnerProductSpace MatrixGroups

namespace JetGeometry

variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}
  {W : SampleSpace → κ ⊕ κ → 𝓞 F} {a c : κ → DigitProfile} {θ : DigitProfile}
  {Ω Ψ : LimitBundleFiltration A}

local notation "incl" => algebraMap (𝓞 F) F
local notation "shift" s:max => affineLine (incl s) 1 one_ne_zero

variable (𝔭 : HeightOneSpectrum (𝓞 F))

local notation "window₁" => window 1 1 (𝔭.p : ℝ)
local notation "coeff" i:max => (-(fourth 𝔭.p i : 𝓞 F))
local notation "jet" i:max => (fourth 𝔭.p i - (fourth 𝔭.p i)^𝔭.p)

/-- For any prime of odd residue characteristic the fixed and moving degree
tests miss the first Frobenius correction, even on actual linear jet curves. -/
theorem first_digit_separation (odd : 𝔭.p ≠ 2) :
    ∃ (A : FiltrationCone F) (V : SampleSpace → Unit ⊕ Unit → 𝓞 F)
      (L : ℤ → LimitBundleFiltration A),
    A.HasFullNorm (fun _ => window₁) V ∧
    (∀ i, IsJetCurve (fun _ => window₁) 0 (taylorCoordsAt (.some (coeff i)) ∘ V) (L i)) ∧
    (∃ z : A, ∀ (i : ℤ) (s : 𝓞 F),
      (L i).fibre (.some (incl s)) = z ↔ s = (fourth 𝔭.p i : 𝓞 F)) ∧
    (∀ i, (L i).degree = (𝔭.p : ℝ) - 1 ∧
      (𝔭.redBundleFiltration (L i)).degree = (L i).degree) ∧
    ∀ i j : ℤ,
      (i ≠ j → dist ((L i).fibre (.some 0)) ((L j).fibre (.some 0)) ^ 2 = 2 * Real.log 𝔭.p) ∧
      𝔭.redBundleFiltration (L i) = 𝔭.redBundleFiltration (L j) ∧
      (∀ G : GL (Fin 2) F,
        (𝔭.redBundleFiltration ((L i).pullback (RationalMap.mobius G))).degree =
        (𝔭.redBundleFiltration ((L j).pullback (RationalMap.mobius G))).degree) ∧
      (∀ (u w : ℕ → F) (nw : ∀ n, w n ≠ 0),
        (𝔭.redBundleFiltration (varying (fun n => affineLine (u n) _ (nw n)) (L i))).degree =
        (𝔭.redBundleFiltration (varying (fun n => affineLine (u n) _ (nw n)) (L j))).degree) ∧
      (∀ γ : ℕ → GL (Fin 2) F,
        (𝔭.redBundleFiltration (varying (fun n => RationalMap.mobius (γ n)) (L i))).degree =
        (𝔭.redBundleFiltration (varying (fun n => RationalMap.mobius (γ n)) (L j))).degree) ∧
      ((jet i ≡ jet j [ZMOD (𝔭.p : ℤ)^2]) ↔ i ≡ j [ZMOD 𝔭.p]) := by
  obtain ⟨A,V,_,Ω,_,full,_,curve,_,deg,_,distances,good,_⟩ := same_distances 𝔭
  let L (i : ℤ) := Ω.pullback (shift (coeff i))
  have step := first_window 𝔭.prime_p
  have period : IsPeriodSum 𝔭.p 1 window₁ := step.left ()
  have finite := curve.toMeetsConditions.finite
  have curves (i) := translated_pencil (coeff i) full
    (fun _ : Unit => period.eq_one) step.interlaced curve
  have fin (i) : (L i).HasFiniteDegree := finite.pullback _
  have degrees (i) : (L i).degree = (𝔭.p : ℝ) - 1 ∧
      (𝔭.redBundleFiltration (L i)).degree = (L i).degree := by
    have d : (L i).degree = Ω.degree := mobius_degree _ finite
    have inside : 𝔭.valuation F (incl (coeff i)) ≤ 1 := 𝔭.valuation_le_one _
    have red := (affine_reduction 𝔭 (incl (coeff i)) 1 one_ne_zero finite good).1
    exact ⟨d.trans deg,(red ⟨map_one _,inside⟩).trans d.symm⟩
  have unit (i : ℤ) : 𝔭.toResidue (coeff i) = 1 := by
    simp [fourth]
  have mark (i : ℤ) (s : 𝓞 F) :
      (L i).fibre (.some (incl s)) = Ω.fibre (.some 0) ↔ s = (fourth 𝔭.p i : 𝓞 F) := by
    unfold L
    rw [fibre_pullback,
      affineLine_finite,one_mul,← map_add]
    constructor
    · intro eq
      by_contra ne
      have nz : s + (coeff i) ≠ 0 := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr ne
      have h := (distances (.some (s + (coeff i))) (.some 0) (by simpa using nz)).1
      have pos : 0 < Real.log 𝔭.p := Real.log_pos (by exact_mod_cast 𝔭.prime_p.one_lt)
      change dist (Ω.fibre (.some (incl (s + (coeff i))))) (Ω.fibre (.some (incl 0))) ^ 2 =
        2 * Real.log 𝔭.p at h
      rw [map_zero,eq,dist_self] at h
      linarith
    · intro eq
      rw [eq,add_neg_cancel,map_zero]
  refine ⟨A,V,L,full,curves,⟨_,mark⟩,degrees,fun i j => ?_⟩
  have d := (degrees i).1.trans (degrees j).1.symm
  refine ⟨?_,congruent_pulls 𝔭 ((unit i).trans (unit j).symm) finite,
    fixed_frames 𝔭 (fin i) (fin j) d (degrees i).2 (degrees j).2,
    moving_frames 𝔭 (fin i) (fin j) d (degrees i).2 (degrees j).2,
    moving_projective 𝔭 (fin i) (fin j) d (degrees i).2 (degrees j).2,
    defect_iff (𝔭.prime_p.odd_of_ne_two odd) i j⟩
  intro ne
  have pn : (𝔭.p:ℤ) ≠ 0 := by exact_mod_cast 𝔭.prime_p.ne_zero
  have apart : (coeff i) ≠ (coeff j) := by
    intro e
    have h : (𝔭.p:ℤ)*i - 1 = (𝔭.p:ℤ)*j - 1 := Int.cast_injective (neg_injective e)
    exact ne (mul_left_cancel₀ pn (sub_left_inj.mp h))
  have h := (distances (.some (coeff i)) (.some (coeff j)) (by simpa using apart)).1
  simp only [L,fibre_pullback,affineLine_finite,mul_zero,zero_add]
  exact h

end JetGeometry
