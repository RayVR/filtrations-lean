import CriticalPeriod
import FibreCollision

/-!
# Good reduction for one complete period of gaps

For a pair that is uniform modulo a prime power, the argument
for narrow pencils extends to a one-digit extension on a full
period. The endpoint estimate applies to the original curve.
There is no passage to the degree of a limit of varying curves.
-/

noncomputable section
open NumberField IsDedekindDomain ParabolicBundle LimitBundleFiltration
open FiltrationCone CatZeroCone Discrete ModP DigitProfile SpectralMeasure LatticeBox
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F R : Type} [Field F] [NumberField F] [CommRing R] {A : FiltrationCone F}
  {Ω : LimitBundleFiltration A} {a c : Unit → DigitProfile}
  {r m : ℕ} {lo : ℝ≥0} {𝔭 : HeightOneSpectrum (𝓞 F)}
  {θ : DigitProfile} {Φ : SplittingHoms F R Unit} {V U : SampleSpace → R}

local notation "Δ" => PolynomialCoords.orbitDegreeBound (Sum.elim a c) (linearPolynomialCoords Unit)
local notation "redΩ" => (𝔭.redBundleFiltration Ω)
local notation "W" => (SplittingHoms.prod Φ ∘ pair V U)
local notation "T" => (fun s y b => IsLocalDegreeCondition (A := A)
  (linearPolynomialCoords Unit) (Sum.elim a c) W s b y)
local notation "ζ" X:max => A.digitPoint (fun _ => θ) (Φ ∘ X)

/-- Uniformity of both coefficients together suffices for good
reduction in the one-digit case. The gap may reach the upper
endpoint of the period and approach its lower endpoint. -/
theorem uniform_reduction (h : IsOneDigitExtension 𝔭.p r lo a c)
    (period : IsPeriodSum 𝔭.p m θ) (support : ∀ k, (a k).IsSupportedIn θ)
    (joint : UniformMod (𝔭.p ^ m) (pair V U))
    (curve : IsJetCurve a c W Ω) : (redΩ).degree = Δ := by
  have paired {X Y : SampleSpace → R} (ok : UniformMod (𝔭.p^m) (pair X Y)) (s) :
      ⟪(redΩ).fibre s,𝔭.red (ζ X)⟫ + ⟪(redΩ).fibre s,𝔭.red (ζ Y)⟫ ≤
        profileMass a + profileMass c := by
    rw [period.red_digitPoint ok.fst,period.red_digitPoint ok.snd]
    exact information_cap 𝔭 curve ok.uniform_pair _
  have test {s} {X : SampleSpace → R} (top : line s ∘ W = Φ ∘ X)
      (ok : UniformMod (𝔭.p^m) X) {t : ℝ≥0} {b}
      (le : b ≤ t * profileMass c + h.gapWeight t) : T s (t • ζ X) b := by
    have full : A.HasFullNorm (fun _ => θ) (Φ ∘ X) := period.hasFullNorm_hom ok
    exact h.isCondition_smul_of_eq_one full.isCompactlySupported support
      (top ▸ full.absorbsTranslation) (by simpa)
  have pole (t : ℝ≥0) : T .infty (t • ζ U) (t * profileMass c + h.gapWeight t) :=
    test (by simp [funext_iff]) joint.snd le_rfl
  have low (w : ℕ) : T (w : 𝓞 F) (lo • ζ (V + (w : R) • U)) (lo * profileMass a) :=
    test (by simp [funext_iff]) (joint.pair_add_smul w).fst
      (h.mul_profileMass_le_add_gapWeight fun k j μ ne => (h.gap k j μ ne).1.le)
  have kept {u : 𝓞 F} {x b} (hit : T u x b) :
      b ≤ localParabolicDegree (𝔭.toResidue u) (𝔭.red x) redΩ :=
    endpoint_contacts (𝔭 := 𝔭) h curve.toMeetsConditions pole
      (fun w => low w) (fun w => paired (joint.pair_add_smul w)) hit
  let f := (redΩ).fibre (𝔭.toResidue (1 : ℕ))
  have first : lo * profileMass a ≤ lo * ⟪f,𝔭.red (ζ (V+U))⟫ := by
    grw [kept (low 1),localParabolicDegree_le_inner_fibre,𝔭.red_smul,
      CatZeroCone.inner_smul_right,Nat.cast_one (R := R),one_smul]
  have both : ⟪f,𝔭.red (ζ (V+U))⟫ + ⟪f,𝔭.red (ζ V)⟫ ≤ profileMass a + profileMass c :=
    paired (by simpa [add_comm U] using joint.swap.pair_add_smul 1) _
  have cap : ⟪f,𝔭.red (ζ V)⟫ ≤ profileMass c := by
    linarith [le_of_mul_le_mul_left first (NNReal.coe_pos.mpr h.lo_pos)]
  let t := (𝔭.p : ℝ≥0) * lo
  have high : T (0 : 𝓞 F) (t • ζ V) (t * profileMass c + Δ) :=
    test (by simp [funext_iff]) joint.fst (add_le_add_right
      (h.orbitDegreeBound_le_gapWeight fun k j μ ne => by simpa [t] using (h.gap k j μ ne).2) _)
  have finite : (redΩ).HasFiniteDegree := ⟨_,curve.degreeLE_red 𝔭⟩
  refine (curve.degreeLE_red 𝔭).degree_le.antisymm ?_
  refine le_of_add_le_add_left (a := t * profileMass c) ?_
  calc t * profileMass c + Δ
    _ ≤ localParabolicDegree (𝔭.toResidue 0) (𝔭.red (t • ζ V)) redΩ := kept high
    _ ≤ ⟪redΩ,const (𝔭.red (t • ζ V))⟫ + (redΩ).degree := finite.localParabolicDegree_le ..
    _ ≤ ⟪f,𝔭.red (t • ζ V)⟫ + (redΩ).degree :=
      add_le_add_left (inner_const_le_inner_fibre ..) _
    _ ≤ _ := by rw [𝔭.red_smul,CatZeroCone.inner_smul_right]; grw [cap]

end JetGeometry
