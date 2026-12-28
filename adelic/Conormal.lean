import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Kaehler

/-!
# The conormal test at a maximal ideal

If the residue field contains the base domain of characteristic zero,
the conormal map is injective. This test does not require a
principal ideal or a smooth ambient ring.
-/

noncomputable section

open KaehlerDifferential TensorProduct

namespace ArithmeticLine

variable {R A K : Type} [CommRing R] [CommRing A] [Field K]

/-- The residue extension factors through the fraction field.
In characteristic zero a transcendence basis leaves a separable extension. -/
private theorem smooth_residue [IsDomain R] [CharZero R] [Algebra R K]
    (inj : Function.Injective (algebraMap R K)) : Algebra.FormallySmooth R K := by
  let F := FractionRing R
  let : Algebra F K := (IsFractionRing.lift (K := F) inj).toAlgebra
  let : IsScalarTower R F K := IsScalarTower.of_algebraMap_eq
    (fun x => (IsFractionRing.lift_algebraMap (K := F) inj x).symm)
  have : Algebra.FormallySmooth R F :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors R)
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis F K
  have := hs.isAlgebraic_field
  have : Algebra.FormallySmooth F K :=
    Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1
  exact Algebra.FormallySmooth.comp R F K

variable [Algebra R A]

/-- A section over a square-zero thickening gives a retraction of the conormal map. -/
private theorem conormal_injective [Algebra R K] [Algebra A K] [IsScalarTower R A K]
    [Algebra.FormallySmooth R K] (onto : Function.Surjective (algebraMap A K)) :
    Function.Injective (kerCotangentToTensor R A K) := by
  let f := (IsScalarTower.toAlgHom R A K).kerSquareLift
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨a,rfl⟩ := onto x
    exact ⟨Ideal.Quotient.mk _ a,AlgHom.kerSquareLift_mk _ _⟩
  have nil : IsNilpotent (RingHom.ker f.toRingHom) := by
    refine ⟨2,?_⟩
    rw [AlgHom.ker_kerSquareLift,Ideal.cotangentIdeal_square]
    rfl
  let g := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R K) f surj nil
  have hg : f.comp g = AlgHom.id R K := Algebra.FormallySmooth.comp_liftOfSurjective _ _ _ _
  obtain ⟨l,hl⟩ := (retractionKerCotangentToTensorEquivSection (R := R) onto).symm ⟨g,hg⟩
  exact Function.LeftInverse.injective (g := l) (fun x => DFunLike.congr_fun hl x)

variable (R) in
/-- At a maximal ideal that contains no nonzero constant, the
differential of a member vanishes in the fibre exactly when
the member belongs to the square of the ideal. -/
theorem conormal_test [IsDomain R] [CharZero R] {M : Ideal A}
    (maximal : M.IsMaximal) (disjoint : ∀ r : R, algebraMap R A r ∈ M → r = 0)
    {y : A} (hy : y ∈ M) :
    (1 : A ⧸ M) ⊗ₜ[A] D R A y = 0 ↔ y ∈ M ^ 2 := by
  let : Field (A ⧸ M) := Ideal.Quotient.field _
  have ker : RingHom.ker (algebraMap A (A ⧸ M)) = M := Ideal.mk_ker
  have inj : Function.Injective (algebraMap R (A ⧸ M)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [IsScalarTower.algebraMap_apply R A (A ⧸ M),Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem] at hx
    exact disjoint x hx
  have := smooth_residue inj
  let J := RingHom.ker (algebraMap A (A ⧸ M))
  have mem : y ∈ J := by rw [show J = M from ker]; exact hy
  have mono := conormal_injective (R := R) (A := A) (K := A ⧸ M) Ideal.Quotient.mk_surjective
  change kerCotangentToTensor R A (A ⧸ M) (J.toCotangent ⟨y,mem⟩) = 0 ↔ _
  rw [map_eq_zero_iff _ mono,Ideal.toCotangent_eq_zero]
  change y ∈ J ^ 2 ↔ _
  rw [show J = M from ker]

end ArithmeticLine
