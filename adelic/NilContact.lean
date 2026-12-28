import Mathlib

/-!
# Rational maps with a square-zero correction

Let e² = 0. The denominator 1 − eB is a unit. The quotient
of X^p + eA by 1 − eB is X^p + e(A + X^p B). The contact
conditions for this quotient descend to the residue field.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {R K : Type} [CommRing R] [Field K] {p n : ℕ} {e : R}

/-- A contact of a multiple of e depends only on the reductions of the
polynomial and of the source section. -/
theorem nil_contact (σ : R →+* K) (ker : ∀ x, e*x = 0 ↔ σ x = 0)
    (z : R) (f : R[X]) (n : ℕ) :
    (X-C z)^n ∣ C e * f ↔ (X-C (σ z))^n ∣ f.map σ := by
  rw [X_sub_C_pow_dvd_iff,← taylor_apply,taylor_mul,taylor_C,X_pow_dvd_iff,
    X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [coeff_C_mul,ker,← coeff_map,map_taylor]

/-- The denominator introduces no poles in the finite chart. -/
theorem nil_denominator (sq : e^2 = 0) (B : R[X]) : IsUnit (1 - C e * B) := by
  have n : IsNilpotent (C e * B) := by
    refine ⟨2,?_⟩
    rw [mul_pow,← map_pow,sq,map_zero,zero_mul]
  exact n.isUnit_one_sub

/-- Multiplication by the denominator recovers the normalized numerator. -/
theorem nil_fraction (sq : e^2 = 0) (A B : R[X]) (p : ℕ) :
    (1 - C e * B) * (X^p + C e * (A + X^p * B)) = X^p + C e * A := by
  have h : (C e)^2 = 0 := by rw [← map_pow,sq,map_zero]
  linear_combination -(B * (A + X^p * B)) * h

/-- The divisibility for a rational map over R is equivalent to a polynomial
contact over K. The source can be any lift of its residue. -/
theorem nil_fraction_contact [Fact p.Prime] [CharP R p] (le : n ≤ p)
    (σ : R →+* K) (ker : ∀ x, e*x = 0 ↔ σ x = 0) (sq : e^2 = 0)
    (z v : R) (A B : R[X]) :
    (X-C z)^n ∣ X^p + C e * A - C (z^p + e*v) * (1 - C e * B) ↔
    (X-C (σ z))^n ∣ A.map σ + X^p * B.map σ - C (σ v) := by
  have eq :
      X^p + C e * A - C (z^p + e*v) * (1 - C e * B) =
        (1 - C e * B) * ((X-C z)^p + C e * (A + X^p * B-C v)) := by
    rw [sub_pow_char (p := p),map_add,map_mul,map_pow]
    linear_combination -nil_fraction sq A B p
  rw [eq,(nil_denominator sq B).dvd_mul_left,dvd_add_right (pow_dvd_pow _ le),
    nil_contact σ ker,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]

end ArithmeticLine.Legendre
