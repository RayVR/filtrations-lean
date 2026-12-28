import DegreeTest
import FibreProducts
import New.Model.Adelic.Main

/-!
# The complete matrix of fibre distances misses a degree drop

The first digit on the interval (1,p] gives squared norm log p.
All distinct centres have inner product zero. The pencils
V + TU and pV + TU have the same distances at every pair of
centres. Only the first keeps its degree at the chosen prime.
-/

noncomputable section
open NumberField IsDedekindDomain ParabolicBundle LimitBundleFiltration
open FiltrationCone CatZeroCone Discrete ModP DigitProfile SpectralMeasure LatticeBox
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] (𝔭 : HeightOneSpectrum (𝓞 F))

local notation "θ" => window 1 1 (𝔭.p : ℝ)
local notation "a" => (fun _ : Unit => θ)
local notation "At" X:max u:max => LimitBundleFiltration.fibre X (OnePoint.map (algebraMap (𝓞 F) F) u)

theorem integral_distances {A : FiltrationCone F} {W : SampleSpace → Unit ⊕ Unit → 𝓞 F}
    {Ω : LimitBundleFiltration A} (full : A.HasFullNorm (fun _ => θ) W)
    (curve : IsJetCurve a 0 W Ω) (s t : OnePoint (𝓞 F)) (ne : s ≠ t) :
    dist (At Ω s) (At Ω t) ^ 2 = 2 * Real.log 𝔭.p := by
  have period : IsPeriodSum 𝔭.p 1 θ := (first_window 𝔭.prime_p).left ()
  have support : ∀ k, (a k).IsSupportedIn θ := fun _ => period.eq_one
  have mass : profileInner a a = Real.log 𝔭.p := by
    rw [profileInner_eq_profileMass support]
    simp [profileMass,period.logMass_eq]
  rw [dist_sq_eq,orthogonal_pencil full support curve ne,norm_fibre,norm_fibre,
    curve.norm_eq,profileNorm_sq,profileInner_sumElim,mass]
  simp [two_mul]

/-- The witnesses exist over every number field at every prime,
with the same digit weights and the same geometric degree. -/
theorem same_distances :
    ∃ (A : FiltrationCone F) (W Z : SampleSpace → Unit ⊕ Unit → 𝓞 F)
        (Ω Ψ : LimitBundleFiltration A),
      A.HasFullNorm (fun _ => θ) W ∧ A.HasFullNorm (fun _ => θ) Z ∧
      IsJetCurve a 0 W Ω ∧ IsJetCurve a 0 Z Ψ ∧
      Ω.degree = (𝔭.p : ℝ) - 1 ∧ Ψ.degree = Ω.degree ∧
      (∀ s t : OnePoint (𝓞 F), s ≠ t →
        dist (At Ω s) (At Ω t)^2 = 2 * Real.log 𝔭.p ∧
        dist (At Ψ s) (At Ψ t)^2 = 2 * Real.log 𝔭.p) ∧
      (𝔭.redBundleFiltration Ω).degree = Ω.degree ∧
      (𝔭.redBundleFiltration Ψ).degree = 0 ∧
      (𝔭.redBundleFiltration Ψ).degree < (𝔭.redBundleFiltration Ω).degree := by
  obtain ⟨A⟩ := (AdelicModel.nonempty F).map FiltrationCone.mk
  let Φ := SplittingHoms.intCoordinates F Unit
  let : NeZero 𝔭.p := ⟨𝔭.prime_p.ne_zero⟩
  obtain ⟨Z,uniform,_⟩ := (DependsOnFinite.const ()).exists_uniformMod 𝔭.p Φ.prod.basis
  have joint : UniformMod 𝔭.p (pair (Prod.fst ∘ Z) (Prod.snd ∘ Z)) := uniform
  obtain ⟨one,h⟩ := degree_test A 𝔭 Φ joint (n := 1) zero_lt_one
  obtain ⟨many,h'⟩ := degree_test A 𝔭 Φ joint 𝔭.prime_p.pos
  obtain ⟨Ω,left,d,good⟩ := h.exists
  obtain ⟨Ψ,right,d',bad⟩ := h'.exists
  rw [ite_eq_right (Nat.not_dvd_of_pos_of_lt zero_lt_one 𝔭.prime_p.one_lt)] at good
  rw [ite_eq_left (dvd_refl _)] at bad
  have pos : 1 < (𝔭.p : ℝ) := by exact_mod_cast 𝔭.prime_p.one_lt
  exact ⟨A,_,_,Ω,Ψ,one,many,left,right,d,d'.trans d.symm,
    fun s t ne => ⟨integral_distances 𝔭 one left s t ne,integral_distances 𝔭 many right s t ne⟩,
    good,bad,by linarith⟩

end JetGeometry
