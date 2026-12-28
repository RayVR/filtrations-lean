import BadPencil
import ScaleResidues
import UniformPencil
import ScaleCollapse

/-!
# An exact divisibility test for the degree after reduction

Let the residues of V and U be jointly uniform modulo p.
For the one-digit weights on (1,p], consider nV + TU. The
degree before reduction is always p−1. The degree after reduction
is p−1 exactly when p does not divide n. If p divides n, its
entire degree vanishes.
-/

noncomputable section
open NumberField IsDedekindDomain ParabolicBundle LimitBundleFiltration
open FiltrationCone CatZeroCone Discrete ModP DigitProfile SpectralMeasure LatticeBox
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F R : Type} [Field F] [NumberField F] [CommRing R] (A : FiltrationCone F)
  (𝔭 : HeightOneSpectrum (𝓞 F)) (Φ : SplittingHoms F R Unit)
  {V U : SampleSpace → R} {n : ℕ}

local notation "θ" => window 1 1 (𝔭.p : ℝ)
local notation "a" => (fun _ : Unit => θ)
local notation "W" => (SplittingHoms.prod Φ ∘ pair (n • V) U)

/-- Along the entire family nV + TU, the degree detects exactly
the multiples of the residue characteristic. -/
theorem degree_test (joint : UniformMod 𝔭.p (pair V U)) (pos : 0 < n) :
    A.HasFullNorm (fun _ => θ) W ∧
    ∃! Ω : LimitBundleFiltration A, IsJetCurve a 0 W Ω ∧
      Ω.degree = (𝔭.p : ℝ) - 1 ∧
      (𝔭.redBundleFiltration Ω).degree = if 𝔭.p ∣ n then 0 else Ω.degree := by
  let X := Φ ∘ V
  let Y := Φ ∘ (V + U)
  have step := first_window 𝔭.prime_p
  have period : IsPeriodSum 𝔭.p 1 θ := step.left ()
  have support : ∀ k, (a k).IsSupportedIn θ := fun _ => period.eq_one
  have fresh : UniformMod (𝔭.p ^ 1) (pair V (V+U)) := by
    simpa [add_comm U] using (joint.swap.pair_add_smul 1).swap
  have orig : A.HasFullNorm (fun _ => θ) (concat X Y) :=
    period.hasFullNorm_hom (C := Φ.prod) fresh
  have ne : (0 : 𝓞 F) ≠ n := by exact_mod_cast pos.ne
  have eq : W = concat ((n : 𝓞 F) • X - (0 : 𝓞 F) • Y) (Y-X) := by
    ext o (k|k) <;> simp [concat,X,Y,Discrete.pair,Nat.cast_smul_eq_nsmul]
  have full : A.HasFullNorm (fun _ => θ) W := eq.symm ▸ interpolant_full ne orig
  obtain ⟨unique,d⟩ := pencil full support step.interlaced
  obtain ⟨Ω,curve⟩ := unique.exists
  have deg := (d Ω curve).1
  refine ⟨full,Ω,⟨curve,deg.trans (first_degree 𝔭.prime_p),?_⟩,
    fun _ other => unique.unique other.1 curve⟩
  split
  next div =>
    let B := Φ.prod ∘ pair V U
    have uniform : UniformMod (𝔭.p^1) (pair V U) := by simpa using joint
    have flat : A.HasFullNorm (fun _ => θ) B := period.hasFullNorm_hom uniform
    obtain ⟨base,data⟩ := pencil flat support step.interlaced
    obtain ⟨Ξ,h⟩ := base.exists
    have good := (uniform_reduction step period support uniform h).trans (data Ξ h).1.symm
    have zero : 𝔭.toResidue (n : 𝓞 F) = 0 := by
      rw [map_natCast,CharP.cast_eq_zero_iff _ 𝔭.p]
      exact div
    have change (o) (i) : W o i = B o i * (n : 𝓞 F) ^
        (linearPolynomialCoords Unit).order ((linearPolynomialCoords Unit).rev i) := by
      cases i <;> simp [B,Discrete.pair,nsmul_eq_mul,mul_comm]
    have under : ∀ i, (Sum.elim a (0 : Unit → DigitProfile) i).IsSupportedIn θ :=
      Sum.rec support fun _ => by simp [IsSupportedIn]
    exact scaled_zero 𝔭 ne.symm zero change flat under (.linear step.interlaced)
      h.toMeetsConditions curve.toMeetsConditions h.norm_eq.le curve.norm_eq.le good.ge
  next good =>
    have uniform : UniformMod (𝔭.p^1) (pair (n • V) U) := by
      simpa only [pow_one] using scale_uniform joint (𝔭.prime_p.coprime_iff_not_dvd.mpr good)
    exact (uniform_reduction step period support uniform curve).trans deg.symm

end JetGeometry
