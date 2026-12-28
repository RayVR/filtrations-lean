import CoefficientLayer
import CoverJacobian

/-!
# A correction across a square-zero ideal

The error polynomial is a multiple of e. Take its residue after
division by e, solve the linearized four-point system, and lift
the solution coefficients. Their lifts can be chosen arbitrarily.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {R K : Type} [CommRing R] [Field K] {p n s : ℕ}
local notation "L" z:max => (X * (X-(1:Polynomial _)) * (X-C z))

variable {e z : R} {A D T Q : R[X]} {u : K}

/-- Multiplication by e identifies the residual equation with the derivative
at the original Frobenius point. -/
theorem correction_test (σ : R →+* K) (ker : ∀ x, e*x = 0 ↔ σ x = 0) (sq : e^2 = 0)
    (a : A.map σ = 0) (d : D.map σ = 1) (t : T.map σ = (L u)^s) (w : σ z = u)
    (err : coverEquation (X^p+A) D T z = C e * Q) (B E J : R[X]) (v : R) :
    coverEquation (X^p+(A+C e*B)) (D+C e*E) (T+C e*J) (z+e*v) = 0 ↔
    coverDerivative (X^p) 1 ((L u)^s) u (B.map σ) (E.map σ) (J.map σ) (σ v) =
      -(Q.map σ) := by
  rw [← add_assoc,equation_step sq,err,← mul_add,layer_zero σ ker,Polynomial.map_add,
    variation_map,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,a,add_zero,
    d,t,w,add_eq_zero_iff_neg_eq,eq_comm]

variable [Fact p.Prime] [CharP K p]

/-- For an ordinary residue, the correction exists and has the correct
degree in all three polynomials. -/
theorem improve_equation (eq : p = 2*s+1) (nz : u ≠ 0) (no : u ≠ 1)
    (fixed : u^p = u) (ord : hasse s u ≠ 0)
    (σ : R →+* K) (onto : Function.Surjective σ) (ker : ∀ x, e*x = 0 ↔ σ x = 0)
    (sq : e^2 = 0) (a : A.map σ = 0) (d : D.map σ = 1)
    (t : T.map σ = (L u)^s) (w : σ z = u)
    (lo : A.natDegree < p) (den : D.natDegree < p) (out : T.natDegree ≤ 2*p-2)
    (err : coverEquation (X^p+A) D T z = C e * Q) :
    ∃ (B E J : R[X]) (v : R),
      (C e*B).natDegree < p ∧ (C e*E).natDegree < p ∧ (C e*J).natDegree ≤ 2*p-2 ∧
      coverEquation (X^p+(A+C e*B)) (D+C e*E) (T+C e*J) (z+e*v) = 0 := by
  have size : (-(Q.map σ)).natDegree < 4*p := by
    rw [natDegree_neg,← layer_degree σ ker,← err]
    exact equation_degree _ (by omega) ((natDegree_add_le _ _).trans
      (max_le (natDegree_X_pow_le _) lo.le)) den out
  obtain ⟨b,g,j,r,bound,degree,small,h⟩ := cover_surjective eq nz no fixed ord size
  obtain ⟨B,rfl⟩ := Polynomial.map_surjective σ onto b
  obtain ⟨E,rfl⟩ := Polynomial.map_surjective σ onto g
  obtain ⟨J,rfl⟩ := Polynomial.map_surjective σ onto j
  obtain ⟨v,rfl⟩ := onto r
  exact ⟨B,E,J,v,(layer_degree σ ker B).trans_lt bound,(layer_degree σ ker E).trans_lt degree,
    (layer_degree σ ker J).trans_le small,(correction_test σ ker sq a d t w err B E J v).mpr h⟩

end ArithmeticLine.Legendre
