import NilContact

/-!
# A divided derivative and ramification modulo p²

The derivative of X^p+pQ is p times X^(p−1)+Q'. Division
precedes reduction. One fixed value and s orders of vanishing
of the divided derivative express contact of order s+1.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {R K : Type} [CommRing R] [Field K] {p n s : ℕ}

/-- If the first s positive integers are units, a prescribed value and
s derivative conditions express exactly s+1 contact conditions. -/
theorem contact_derivative (units : ∀ j : ℕ, 0 < j → j ≤ s → IsUnit (j:R))
    (F : R[X]) (z w : R) :
    (X-C z)^(s+1) ∣ F-C w ↔ F.eval z = w ∧ (X-C z)^s ∣ derivative F := by
  constructor
  · intro h
    have simple := (dvd_pow_self _ (Nat.succ_ne_zero s)).trans h
    have fixed := dvd_iff_isRoot.mp simple
    have d := pow_sub_one_dvd_derivative_of_pow_dvd h
    exact ⟨by simpa [IsRoot,sub_eq_zero] using fixed,by simpa using d⟩
  rintro ⟨fixed,d⟩
  rw [X_sub_C_pow_dvd_iff,← taylor_apply,taylor_derivative,X_pow_dvd_iff] at d
  rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff]
  rintro (_ | j) hj
  · rw [taylor_coeff_zero,eval_sub,fixed,eval_C,sub_self]
  rw [map_sub,taylor_C,coeff_sub,coeff_C,ite_eq_right (by omega),sub_zero]
  have eq := d j (by omega)
  rw [coeff_derivative,← Nat.cast_succ] at eq
  exact (units (j+1) (by omega) (by omega)).mul_right_cancel (eq.trans (zero_mul _).symm)

/-- In a ring of characteristic p², the derivative alone loses one power
of p. Its quotient by p has a well-defined reduction. -/
theorem divided_contact (σ : R →+* K) (ker : ∀ x, (p:R)*x = 0 ↔ σ x = 0)
    (units : ∀ j : ℕ, 0 < j → j ≤ s → IsUnit (j:R))
    (Q : R[X]) (z w : R) :
    (X-C z)^(s+1) ∣ X^p + C (p:R)*Q - C w ↔
    z^p + (p:R)*Q.eval z = w ∧
    (X-C (σ z))^s ∣ X^(p-1) + derivative (Q.map σ) := by
  rw [contact_derivative units,eval_add,eval_pow,eval_X,eval_mul,eval_C,
    map_add,derivative_X_pow,derivative_C_mul,← mul_add,nil_contact σ ker,
    Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,derivative_map]

/-- The value of the corrected map is independent of the initial lift
of its argument. -/
theorem section_independence [CharP K p] (σ : R →+* K)
    (ker : ∀ x, (p:R)*x = 0 ↔ σ x = 0) (res : ∀ x, σ x = 0 → (p:R) ∣ x)
    (Q : R[X]) {z w : R} (same : σ z = σ w) :
    z^p + (p:R)*Q.eval z = w^p + (p:R)*Q.eval w := by
  have sq : (p:R)^2 = 0 := by
    rw [sq,ker,map_natCast,CharP.cast_eq_zero K p]
  have d := dvd_sub_pow_of_dvd_sub (p := p)
    (res (z-w) (by rw [map_sub,same,sub_self])) 1
  have h : z^p = w^p := by simpa [sq,sub_eq_zero] using d
  rw [h,add_right_inj,← sub_eq_zero,← mul_sub,ker,map_sub,← eval₂_at_apply,
    ← eval₂_at_apply,same,sub_self]

end ArithmeticLine.Legendre
