import HarmonicLift

/-!
# The moving fourth point in the odd pullback

Consider a map of degree k+s with multiplicity at least k at
zero and infinity. Its numerator N has exponents from k to k+s.
Its denominator D has exponents from 0 to s. When s < k one
vector c records the coefficients of N and of -D without overlap.

The two divisibilities in this file express multiplicity at least
s+1 at the other two fixed points. They are necessary even before
one asks that N and D have no common zero.
-/

noncomputable section

open Polynomial Finset

namespace ArithmeticLine.Harmonic

variable {R : Type} [CommRing R] {s k : ℕ} {u : R} {c : ℕ → R}

/-- N(X) - u D(X), with signs built into the lower coefficients. -/
def fibre (s k : ℕ) (c : ℕ → R) (u : R) : R[X] :=
  ∑ j ∈ nodes s k, monomial j (if j < k then c j * u else c j)

/-- The two incidence conditions on the coefficients. -/
def ramification (s k : ℕ) (c : ℕ → R) (u : R) : Prop :=
  (X-1)^(s+1) ∣ fibre s k c 1 ∧ (X-C u)^(s+1) ∣ fibre s k c u

private theorem euler_monomial (j l : ℕ) (b : R) :
    X * derivative (monomial j b) - C (l : R) * monomial j b =
      monomial j (b*(j-l : R)) := by
  cases j with
  | zero => simp [mul_comm]
  | succ j =>
    rw [derivative_monomial,X_mul_monomial,Nat.succ_sub_one,
      C_mul_monomial,← map_sub]
    congr 1
    ring

/-- Applying X d/dX - l removes at most one order of vanishing.
On the coefficient of X^j this operator multiplies by j-l. -/
private theorem euler_conditions {S : Finset ℕ}
    (h : (X-C u)^(s+1) ∣ ∑ j ∈ S, monomial j (c j)) :
    moments S s (fun j => c j * u^j) := by
  intro T
  induction T using Finset.induction_on generalizing s c with
  | empty =>
    intro _
    have d := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero s)) h
    have z := eval_eq_zero_of_dvd_of_eval_eq_zero d (x := u) (by simp)
    simpa [eval_finsetSum,value] using z
  | @insert l T out ih =>
    intro size
    rw [card_insert_of_notMem out] at size
    cases s with
    | zero => omega
    | succ s =>
      let b (j : ℕ) := c j * (j-l : R)
      have next : (X-C u)^(s+1) ∣ ∑ j ∈ S, monomial j (b j) := by
        have der := pow_sub_one_dvd_derivative_of_pow_dvd h
        rw [Nat.succ_sub_one] at der
        have same := dvd_trans (pow_dvd_pow (X-C u) (Nat.le_succ (s+1))) h
        have v := (der.mul_left X).sub (same.mul_left (C (l : R)))
        rw [derivative_sum,mul_sum,mul_sum,← sum_sub_distrib] at v
        simpa only [euler_monomial,b] using v
      refine (sum_congr rfl ?_).trans (ih next (Nat.le_of_succ_le_succ size))
      intro j _
      simp only [value,prod_insert out,b]
      ring

theorem fibre_moments (h : (X-C u)^(s+1) ∣ fibre s k c u) :
    moments (nodes s k) s (fun j => c j * u^shift k j) := by
  have h' := euler_conditions (S := nodes s k)
    (c := fun j => if j < k then c j * u else c j) h
  have eq (j : ℕ) : (if j < k then c j * u else c j) * u^j = c j * u^shift k j := by
    unfold shift
    split
    · rw [pow_succ']; ring
    rfl
  simpa only [eq] using h'

/-- A nonzero specialization at the harmonic mark forces the
moving mark to remain harmonic on a neighbourhood. -/
theorem ramification.rigid {K : Type} [Field K] [CharZero K] (h : ramification s k c u)
    (sep : s < k) (hs : Even s) (hk : Odd k) (degree : 1 < k+s)
    (σ : R →+* K) (hu : σ u = -1) (nz : ∃ j ∈ nodes s k, σ (c j) ≠ 0) :
    ∃ b : R, σ b ≠ 0 ∧ b*(u+1) = 0 := by
  have one : (X-C (1 : R))^(s+1) ∣ fibre s k c 1 := by simpa using h.1
  have base : moments (nodes s k) s c := by
    simpa only [one_pow,mul_one] using fibre_moments one
  exact local_rigidity sep hs hk degree σ hu base (fibre_moments h.2) nz

end ArithmeticLine.Harmonic
