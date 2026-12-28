import PrimeKernel
import PrimitiveHarmonic

/-!
# Rigidity in residue characteristic equal to the map degree

Let the residue characteristic p be odd. Prescribe the orders k
at zero and infinity, and s+1 at 1 and u, where k+s=p and s<k
is even. Assume u reduces to −1. Any nonzero solution in the
residue field is Frobenius up to the common scalar on the two
forms. A lift of the coefficients then forces u = −1.
-/
noncomputable section
open Polynomial Finset

namespace ArithmeticLine.Harmonic

variable {R K : Type} [CommRing R] [Field K] {s k : ℕ} [CharP K (k+s)]
  {c : ℕ → R} {u : R}

private theorem two_moments (h : ramification s k c u) :
    moments (nodes s k) s c ∧ moments (nodes s k) s (fun j => c j * u^shift k j) := by
  have one : (X-C (1 : R))^(s+1) ∣ fibre s k c 1 := by simpa using h.1
  exact ⟨by simpa only [one_pow,mul_one] using fibre_moments one,fibre_moments h.2⟩

/-- Every solution has reduction of the form (a X^p, a) in the affine chart.
The lower coefficients in the equations are those of the negative denominator. -/
theorem ramification.frobenius (h : ramification s k c u)
    (sep : s < k) (hs : Even s) (hk : Odd k) (large : 2 < k+s)
    (σ : R →+* K) (hu : σ u = -1) :
    (∀ j ∈ nodes s k, j ≠ 0 → j ≠ k+s → σ (c j) = 0) ∧ σ (c 0) + σ (c (k+s)) = 0 := by
  obtain ⟨base,twist⟩ := two_moments (h.map σ)
  rw [hu] at twist
  exact prime_kernel sep hs hk large base twist

/-- The only movable constant in the last scalar equation has an invertible
coefficient. The conclusion holds over rings with nilpotents. -/
theorem ramification.prime_rigid (h : ramification s k c u)
    (sep : s < k) (hs : Even s) (hk : Odd k) (large : 2 < k+s)
    (σ : R →+* K) (units : ∀ x, σ x ≠ 0 → IsUnit x) (hu : σ u = -1)
    (nz : ∃ j ∈ nodes s k, σ (c j) ≠ 0) :
    u = -1 := by
  obtain ⟨base,other⟩ := two_moments h
  have twist : moments (nodes s k) s (fun j => σ (c j) * (-1)^shift k j) := by
    simpa only [Function.comp_def,map_mul,map_pow,hu] using other.map σ
  have key := prime_moment sep hs hk large (base.map σ) twist nz
  obtain ⟨b,nb,eq⟩ := rigidity_of_moment sep hs hk σ hu base other key
  exact eq_neg_iff_add_eq_zero.mpr ((units b nb).mul_left_cancel (eq.trans (mul_zero _).symm))

/-- If p = k+s, coefficients can vary with the mark. A solution with
nonzero reduction exists precisely when the fourth mark is harmonic. -/
theorem prime_lift_iff (sep : s < k) (hs : Even s) (hk : Odd k) (large : 2 < k+s)
    (σ : R →+* K) (units : ∀ x, σ x ≠ 0 → IsUnit x) (hu : σ u = -1) :
    (∃ c : ℕ → R, ramification s k c u ∧ ∃ j ∈ nodes s k, σ (c j) ≠ 0) ↔ u = -1 := by
  constructor
  · rintro ⟨c,h,nz⟩
    exact h.prime_rigid sep hs hk large σ units hu nz
  intro e
  obtain ⟨d,h,nz⟩ := primitive_harmonic sep hs hk
  obtain ⟨j,hj,ne⟩ := nz (k+s) (by omega)
  refine ⟨Int.castRingHom R ∘ d,?_,j,hj,?_⟩
  · rw [e]
    simpa only [map_neg,map_one] using h.map (Int.castRingHom R)
  simpa only [Function.comp_apply,Int.coe_castRingHom,map_intCast,ne_eq,
    CharP.intCast_eq_zero_iff K (k+s)] using ne

end ArithmeticLine.Harmonic
