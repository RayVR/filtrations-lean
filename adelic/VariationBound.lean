import CoverEquation

/-!
# The last coefficients of the cover equation

There are p free coefficients each in the numerator and denominator.
The ordinate has degree at most 2p−2. In the homogeneous linearized
equation the high coefficients of the denominator vanish. This is
the order at infinity in the four-point problem.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {R K : Type} [CommRing R] [Field K] {p n s : ℕ}
local notation "L" z:max => (X * (X-(1:Polynomial _)) * (X-C z))

local notation "slope" n:max z:max =>
  (X^n*(X^n-1)+(X^n-C z)*(2*X^n-1))
local notation "Jat" p:max s:max u:max A:max B:max J:max v:max =>
  coverDerivative (X^p) 1 ((L u)^s) u A B J v

variable {u v : K} {A B J : K[X]}

/-- The derivative takes values in the same space as the equation. -/
theorem derivative_degree (eq : p = 2*s+1) (u v : K)
    (a : A.natDegree < p) (b : B.natDegree < p) (j : J.natDegree ≤ 2*p-2) :
    (Jat p s u A B J v).natDegree < 4*p := by
  unfold coverDerivative
  compute_degree!
  omega

/-- The coefficient of X^(3p) in the multiplier of B is one. -/
theorem denominator_bound (eq : p = 2*s+1)
    (a : A.natDegree < p) (b : B.natDegree < p) (j : J.natDegree ≤ 2*p-2)
    (limit : (Jat p s u A B J v).natDegree ≤ 3*p+s) : B.natDegree ≤ s := by
  have size : (X^(3*p) * B).natDegree ≤ 3*p+s := by
    have top : X^(3*p) * B = Jat p s u A B J v +
        ((2*(1+C u)*(X^p)^2-3*C u*X^p)*B - slope p u*A +
          C v*X^p*(X^p-1) - C v*X*(X-1)*((L u)^s)^2 + 2*L u*((L u)^s)*J) := by
      rw [pow_mul']
      unfold coverDerivative
      ring
    rw [top]
    refine (natDegree_add_le _ _).trans (max_le limit ?_)
    compute_degree!
    omega
  by_cases h : B = 0
  · simp [h]
  rw [natDegree_X_pow_mul _ h] at size
  omega

variable [Fact p.Prime] [CharP K p]

/-- Over the residue field the first and last variables give a solution. -/
theorem residue_equation (eq : p = 2*s+1) (fixed : u^p = u) :
    coverEquation (X^p) 1 ((L u)^s) u = 0 := by
  unfold coverEquation
  rw [← pow_mul,← pow_succ',show s*2+1 = p by omega,mul_pow,mul_pow,sub_pow_char,
    sub_pow_char,one_pow,← map_pow,fixed,one_mul,mul_one,sub_self]

/-- Modulo the (s+1)-st power of the cubic, only the displacement and the
variation A−X^p B of the quotient remain. -/
theorem variation_congruence (eq : p = 2*s+1) (fixed : u^p = u)
    (zero : Jat p s u A B J v = 0) :
    (L u)^(s+1) ∣ slope p u*(A-X^p*B) - C v*X^p*(X^p-1) := by
  have pos : 1 < p := (Fact.out : p.Prime).one_lt
  have cube : (L u)^p = X^p*(X^p-1)*(X^p-C u) := by
    rw [mul_pow,mul_pow,sub_pow_char,sub_pow_char,one_pow,← map_pow,fixed]
  have e : slope p u*(A-X^p*B) - C v*X^p*(X^p-1) =
      2*(L u)^(s+1)*J - 4*B*(L u)^p - C v*X*(X-1)*(L u)^(s*2) := by
    rw [cube,pow_succ _ s,pow_mul]
    unfold coverDerivative at zero
    linear_combination zero
  rw [e]
  apply dvd_sub
  · exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

end ArithmeticLine.Legendre
