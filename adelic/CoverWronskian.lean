import CoverEquation

/-!
# The derivative of a map on the double cover

The binary quartic has two partial derivatives. The first gives
divisibility of the Wronskian by T. The second is monic of degree
3p and bounds the degree of the quotient, even over a ring with
nilpotent elements.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {R K : Type} [CommRing R] [Field K] {p n s : ℕ}
local notation "L" z:max => (X * (X-(1:Polynomial _)) * (X-C z))

namespace CoverLift

/-- In the quotient rule the denominator is the first argument of the Wronskian. -/
theorem quotient_numerator (N D : R[X]) :
    Polynomial.wronskian D N = derivative N*D - N*derivative D := by
  rw [Polynomial.wronskian,mul_comm D,mul_comm (derivative D)]

theorem wronskian_map {S : Type} [CommRing S] (σ : R →+* S) (N D : R[X]) :
    (Polynomial.wronskian D N).map σ = Polynomial.wronskian (D.map σ) (N.map σ) := by
  simp only [wronskian,Polynomial.map_sub,Polynomial.map_mul,derivative_map]

/-- Partial derivative of DN(N−D)(N−zD) with respect to N. -/
def partialN (N D : R[X]) (z : R) :=
  D*(N*(N-D)+(N-C z*D)*(2*N-D))

/-- Partial derivative with respect to D, with leading term separated. -/
def partialD (N D : R[X]) (z : R) :=
  N^3 + N*D*(3*C z*D - 2*(1+C z)*N)

variable {N D T : R[X]} {z : R}

private theorem differentiated (h : coverEquation N D T z = 0) :
    partialN N D z*derivative N + partialD N D z*derivative D =
      (derivative (L z)*T + 2*L z*derivative T)*T := by
  have d := congrArg derivative h
  unfold coverEquation at d
  simp only [map_zero,derivative_sub,derivative_mul,derivative_C,derivative_pow,
    derivative_X,derivative_one, Nat.cast_ofNat, map_ofNat] at d
  unfold partialN partialD
  simp only [derivative_mul,derivative_sub,derivative_X,derivative_one,derivative_C]
  linear_combination d

/-- Each partial derivative times the Wronskian is divisible by T. -/
theorem derivative_identities (h : coverEquation N D T z = 0) :
    partialN N D z*Polynomial.wronskian D N =
      T*(D*(derivative (L z)*T+2*L z*derivative T)-4*derivative D*L z*T) ∧
    partialD N D z*Polynomial.wronskian D N =
      T*(4*derivative N*L z*T-N*(derivative (L z)*T+2*L z*derivative T)) := by
  have d := differentiated h
  have e : N*partialN N D z + D*partialD N D z = 4*L z*T^2 := by
    unfold partialN partialD
    unfold coverEquation at h
    linear_combination 4*h
  rw [quotient_numerator]
  constructor
  · linear_combination D*d - derivative D*e
  linear_combination derivative N*e - N*d

theorem denominator_partial [Nontrivial R] (mon : N.Monic)
    (deg : N.natDegree = p) (den : D.natDegree < p) (z : R) :
    (partialD N D z).Monic ∧ (partialD N D z).natDegree = 3*p := by
  have size : (N^3).natDegree = 3*p := by rw [mon.natDegree_pow,deg]
  have small : (N*D*(3*C z*D-2*(1+C z)*N)).natDegree < (N^3).natDegree := by
    rw [size]
    compute_degree!
    omega
  exact ⟨(mon.pow 3).add_of_left (degree_lt_degree small),
    (natDegree_add_eq_left_of_natDegree_lt small).trans size⟩

theorem multiplier_bound (deg : N.natDegree = p) (pos : 2 ≤ p)
    (ord : T.natDegree ≤ 2*p-2) (z : R) :
    (4*derivative N*L z*T-N*(derivative (L z)*T+2*L z*derivative T)).natDegree ≤ 3*p := by
  have nd := natDegree_derivative_le N
  have td := natDegree_derivative_le T
  have ld := natDegree_derivative_le (L z)
  have l : (L z).natDegree ≤ 3 := by compute_degree!
  generalize derivative (L z) = J at ld ⊢
  compute_degree!
  omega

end CoverLift
end ArithmeticLine.Legendre
