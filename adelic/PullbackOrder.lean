import ProjectiveDistances
import HarmonicCommutation

/-!
# The order of two pullbacks matters away from the tested fibres

At the four marked points and at the square roots of −1 the
two compositions give the same fibre. On a single full pencil
the other fibres separate the compositions outside a finite set.
The residue characteristic used for the pencil is arbitrary.
-/
noncomputable section
open NumberField IsDedekindDomain ParabolicBundle LimitBundleFiltration
open FiltrationCone CatZeroCone Discrete ModP DigitProfile SpectralMeasure Matrix
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {W : SampleSpace → Unit ⊕ Unit → 𝓞 F} {Ω : LimitBundleFiltration A}

local notation "incl" => algebraMap (𝓞 F) F

open ArithmeticLine.Harmonic Filter OnePoint

omit [NumberField F] in
private theorem fixes_axes {φ : RationalMap F} {s k : ℕ} (h : fourOrders s k (-1) φ)
    (pos : 0 < k) (r : OnePoint F)
    (mark : r = (0:F) ∨ r = ∞ ∨ r = (1:F) ∨ r = (-1:F)) : φ r = r := by
  obtain ⟨_,zero,infty,one,minus⟩ := h
  rcases mark with rfl|rfl|rfl|rfl
  · exact RationalMap.apply_eq_of_le_multiplicity pos.ne' zero
  · exact RationalMap.apply_eq_of_le_multiplicity pos.ne' infty
  · exact RationalMap.apply_eq_of_le_multiplicity (Nat.succ_ne_zero s) one
  exact RationalMap.apply_eq_of_le_multiplicity (Nat.succ_ne_zero s) minus

variable (𝔭 : HeightOneSpectrum (𝓞 F))
local notation "θ" => window 1 1 (𝔭.p : ℝ)
local notation "a" => (fun _ : Unit => θ)

/-- The order of pullback is visible on a cofinite set of fibres of
each full pencil. The distance is independent of both degrees. -/
theorem pullback_distances {s k t l q : ℕ} [Fact q.Prime] {φ ψ : RationalMap F}
    (f : fourOrders s k (-1) φ) (g : fourOrders t l (-1) ψ)
    (left : s < k) (hs : Even s) (hk : Odd k) (hard : 2 ≤ k)
    (right : t < l) (ht : Even t) (hl : Odd l) (pos : 0 < t)
    (small : k+s < q) (degree : l+t = q)
    (full : A.HasFullNorm (fun _ => θ) W) (curve : IsJetCurve a 0 W Ω) :
    ∀ᶠ x : F in cofinite, dist (((Ω.pullback φ).pullback ψ).fibre x)
      (((Ω.pullback ψ).pullback φ).fibre x)^2 = 2*Real.log 𝔭.p := by
  filter_upwards [different_off_finite f g left hs hk hard right ht hl pos small degree]
    with x ne
  simp only [fibre_pullback]
  exact projective_distances 𝔭 full curve _ _ ne

/-- The maps of degrees five and seven give an explicit test.
Both orders agree at every point named by the interpolation theorem. -/
theorem test_fibres (full : A.HasFullNorm (fun _ => θ) W) (curve : IsJetCurve a 0 W Ω) :
    ∃ φ ψ : RationalMap F, fourOrders 2 3 (-1) φ ∧ fourOrders 2 5 (-1) ψ ∧
      let U := (Ω.pullback φ).pullback ψ
      let V := (Ω.pullback ψ).pullback φ
      U ≠ V ∧ ‖U‖ = ‖V‖ ∧
      (∀ r : OnePoint F, r = (0:F) ∨ r = ∞ ∨ r = (1:F) ∨ r = (-1:F) →
        U.fibre r = V.fibre r) ∧
      (∀ I : F, I^2 = -1 → U.fibre I = V.fibre I) ∧
      ∀ᶠ x : F in cofinite, dist (U.fibre x) (V.fibre x)^2 = 2*Real.log 𝔭.p := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨φ,f,fi⟩ := harmonic_map (F := F) (s := 2) (k := 3) (by decide) (by decide)
  obtain ⟨ψ,g,gi⟩ := harmonic_map (F := F) (s := 2) (k := 5) (by decide) (by decide)
  have d := pullback_distances 𝔭 (q := 7) f g (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl full curve
  refine ⟨φ,ψ,f,g,?_,?_,fun r hr => ?_,fun I sq => ?_,d⟩
  · intro eq
    obtain ⟨x,h⟩ := d.exists
    rw [eq,dist_self] at h
    have pos := Real.log_pos (show (1:ℝ) < 𝔭.p by exact_mod_cast 𝔭.prime_p.one_lt)
    linarith
  · simp only [norm_pullback]
  · simp only [fibre_pullback,fixes_axes f (by decide) r hr,fixes_axes g (by decide) r hr]
  simp only [fibre_pullback]
  have i₅ : (I^(3+2))^2 = -1 := by rw [← pow_mul,mul_comm,pow_mul,sq]; norm_num
  have i₇ : (I^(5+2))^2 = -1 := by rw [← pow_mul,mul_comm,pow_mul,sq]; norm_num
  rw [gi I sq,fi I sq,fi _ i₇,gi _ i₅,← pow_mul,← pow_mul,mul_comm]

end JetGeometry
