import Mathlib

/-!
# The three finite branch sections of the Legendre double cover

Modulo the maximal ideal, the three sections are distinct and
the map fixes each of them. Contact with the product of the
three factors then separates into three contact conditions.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {R K : Type} [CommRing R] [Field K] {p n s : ℕ}

local notation "L" z:max => (X * (X-1) * (X-C z))

theorem coprime_at {a : R} {G : R[X]} (unit : IsUnit (G.eval a)) :
    IsCoprime (X-C a) G := by
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv'.mp unit
  obtain ⟨Q,e⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := G)
  have h : C b * C (G.eval a) = 1 := by rw [← map_mul,hb,map_one]
  refine ⟨-C b * Q,C b,?_⟩
  linear_combination C b * e + h

theorem separate_contacts {z : R} (G : R[X]) (n : ℕ)
    (a : IsCoprime X (G-1)) (b : IsCoprime X (G-C z))
    (c : IsCoprime (X-1) G) (d : IsCoprime (X-1) (G-C z))
    (e : IsCoprime (X-C z) G) (f : IsCoprime (X-C z) (G-1)) :
    (L z)^n ∣ (L z).comp G ↔
      X^n ∣ G ∧ (X-1)^n ∣ G-1 ∧ (X-C z)^n ∣ G-C z := by
  rw [mul_pow,mul_pow,mul_comp,mul_comp,sub_comp,sub_comp,X_comp,one_comp,C_comp]
  constructor
  · intro h
    have first := (dvd_mul_right _ _).trans h
    have hz := (dvd_mul_right _ _).trans first
    have ho := (dvd_mul_left _ _).trans first
    have ht := (dvd_mul_left _ _).trans h
    exact ⟨a.pow_left.dvd_of_dvd_mul_right (b.pow_left.dvd_of_dvd_mul_right hz),
      c.pow_left.dvd_of_dvd_mul_left (d.pow_left.dvd_of_dvd_mul_right ho),
      (e.mul_right f).pow_left.dvd_of_dvd_mul_left ht⟩
  rintro ⟨z,o,u⟩
  exact mul_dvd_mul (mul_dvd_mul z o) u

/-- All three coprimality tests use only the reductions of the sections. -/
theorem branch_contacts [CharP K p] (σ : R →+* K)
    (units : ∀ x, σ x ≠ 0 → IsUnit x) {z : R}
    (nz : σ z ≠ 0) (no : σ z ≠ 1) (fixed : (σ z)^p = σ z) (pos : 0 < p)
    {G : R[X]} (red : G.map σ = X^p) (n : ℕ) :
    (L z)^n ∣ (L z).comp G ↔
      X^n ∣ G ∧ (X-1)^n ∣ G-1 ∧ (X-C z)^n ∣ G-C z := by
  have at_point (x : R) : σ (G.eval x) = (σ x)^p := by
    rw [← eval₂_at_apply,← eval_map,red,eval_pow,eval_X]
  have sep (x y : R) (ne : (σ x)^p ≠ σ y) : IsCoprime (X-C x) (G-C y) :=
    coprime_at (units _ (by rw [eval_sub,eval_C,map_sub,at_point]; exact sub_ne_zero.mpr ne))
  refine separate_contacts G n ?_ ?_ ?_ ?_ ?_ ?_
  · simpa using sep 0 1 (by simp [pos.ne'])
  · simpa using sep 0 z (by simpa [pos.ne'] using nz.symm)
  · simpa using sep 1 0 (by simp)
  · simpa using sep 1 z (by simpa using no.symm)
  · simpa using sep z 0 (by rwa [fixed,map_zero])
  · simpa using sep z 1 (by rwa [fixed,map_one])

end ArithmeticLine.Legendre
