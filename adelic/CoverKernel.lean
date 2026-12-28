import VariationBound
import NormalizedPair
import BranchContact

/-!
# The derivative of the cover equation at Frobenius

At an ordinary Legendre parameter, the normalized four-point
conditions annihilate the displacement. The remaining variation
of the quotient then vanishes, as do the individual coefficients.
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

variable [Fact p.Prime] [CharP K p]

private theorem variation_contacts (eq : p = 2*s+1)
    (nz : u ≠ 0) (no : u ≠ 1) (fixed : u^p = u) {H : K[X]}
    (cong : (L u)^(s+1) ∣ slope p u*H - C v*X^p*(X^p-1)) :
    X^(s+1) ∣ H ∧ (X-1)^(s+1) ∣ H ∧ (X-C u)^(s+1) ∣ H-C v := by
  have pn := (Fact.out : p.Prime).ne_zero
  let P : K[X] := slope p u
  have a : IsCoprime X P := by
    have unit : IsUnit (P.eval 0) := isUnit_iff_ne_zero.mpr (by simp [P,pn,nz])
    simpa using coprime_at unit
  have b : IsCoprime (X-1) P := by
    have unit : IsUnit (P.eval 1) := by
      apply isUnit_iff_ne_zero.mpr
      simpa [P,show (2:K)-1 = 1 by ring] using sub_ne_zero.mpr no.symm
    simpa using coprime_at unit
  have c : IsCoprime (X-C u) P := by
    apply coprime_at
    apply isUnit_iff_ne_zero.mpr
    simp [P,fixed,nz,sub_ne_zero.mpr no]
  have first : (X:K[X])^(s+1) ∣ C v*X^p*(X^p-1) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _
  have next : (X-1)^(s+1) ∣ C v*X^p*(X^p-1) := by
    have d : (X-1:K[X])^p = X^p-1 := by rw [sub_pow_char,one_pow]
    rw [← d]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  have last : (X-C u)^(s+1) ∣ P*C v - C v*X^p*(X^p-1) := by
    have d : (X-C u)^p = X^p-C u := by rw [sub_pow_char,← map_pow,fixed]
    have form : P*C v - C v*X^p*(X^p-1) = (X^p-C u)*((2*X^p-1)*C v) := by
      unfold P
      ring
    rw [form,← d]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  rw [mul_pow,mul_pow] at cong
  have split := (dvd_mul_right _ _).trans cong
  refine ⟨a.pow_left.dvd_of_dvd_mul_left ((dvd_sub_left first).mp
    ((dvd_mul_right _ _).trans split)),b.pow_left.dvd_of_dvd_mul_left
    ((dvd_sub_left next).mp ((dvd_mul_left _ _).trans split)),?_⟩
  apply c.pow_left.dvd_of_dvd_mul_left
  have together := ((dvd_mul_left _ _).trans cong).sub last
  rw [mul_sub]
  simpa only [sub_sub_sub_cancel_right] using together

/-- The linearized cover equation has trivial kernel at an ordinary point. -/
theorem cover_kernel (eq : p = 2*s+1) (nz : u ≠ 0) (no : u ≠ 1)
    (fixed : u^p = u) (ord : hasse s u ≠ 0)
    (a : A.natDegree < p) (b : B.natDegree < p) (j : J.natDegree ≤ 2*p-2)
    (zero : Jat p s u A B J v = 0) :
    A = 0 ∧ B = 0 ∧ J = 0 ∧ v = 0 := by
  have hp := (Fact.out : p.Prime).one_lt
  have short := denominator_bound (u := u) (v := v) eq a b j (by rw [zero,natDegree_zero]; omega)
  have bound : (A-X^p*B).natDegree ≤ 3*s+1 := by
    compute_degree!
    omega
  obtain ⟨z,o,t⟩ := variation_contacts eq nz no fixed (variation_congruence eq fixed zero)
  have van := (tangent_iff eq nz no v).mp ⟨_,bound,z,o,t⟩
  have hv := (mul_eq_zero.mp van).resolve_right ord
  subst v
  obtain ⟨H,_,unique,_⟩ := tangent_test eq nz no (0:K)
  have low := (pow_dvd_pow _ (Nat.le_succ s)).trans t
  have h₀ : (0:K[X]) = H := unique 0 (by simp) (dvd_zero _) (dvd_zero _) (by simp)
  have h : A+X^p*(-B) = (0:K[X])+X^p*0 := by
    simpa [sub_eq_add_neg] using (unique _ bound z o low).trans h₀.symm
  obtain ⟨ha,hb⟩ := correction_unique a (by simp; omega) h
  rw [neg_eq_zero] at hb
  subst A B
  have two : (2:K) ≠ 0 := by
    rw [← Nat.cast_ofNat,ne_eq,CharP.cast_eq_zero_iff K p]
    exact fun d => (Nat.le_of_dvd (by decide) d).not_gt (by omega)
  have one : (X-1:K[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1:K)
  have ne : L u ≠ 0 := mul_ne_zero (mul_ne_zero X_ne_zero one) (X_sub_C_ne_zero _)
  have d : (2:K[X]) ≠ 0 := by simpa only [map_ofNat] using (C_ne_zero.mpr two)
  simp only [coverDerivative,map_zero,mul_zero,zero_mul,add_zero,sub_zero,zero_sub,neg_eq_zero] at zero
  exact ⟨rfl,rfl,(mul_eq_zero.mp zero).resolve_left (mul_ne_zero (mul_ne_zero d ne)
    (pow_ne_zero s ne)),rfl⟩

end ArithmeticLine.Legendre
