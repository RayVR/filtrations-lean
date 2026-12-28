import Mathlib

/-!
# The last coefficient at a moving fourth mark

For p = 2s + 1, the coefficient of degree p−1 in a polynomial
of degree at most 2p−2 is invariant under translation. Applied
to the Legendre cubic to the power s, this identifies the
Hasse coefficient with one Taylor coefficient at the mark.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {K : Type} [Field K] {p s : ℕ}

private theorem translate_top (u : K) {f : K[X]} {n : ℕ} (le : f.natDegree ≤ n) :
    (taylor u f).coeff n = f.coeff n := by
  rcases le.eq_or_lt with rfl | lt
  · exact coeff_taylor_natDegree u f
  rw [coeff_eq_zero_of_natDegree_lt lt,
    coeff_eq_zero_of_natDegree_lt ((natDegree_taylor f u).trans_lt lt)]

/-- In characteristic p the term of degree p−1 is independent of the
origin up to degree 2p−2. The upper bound excludes the next Cartier term. -/
theorem translate_coeff [Fact p.Prime] [CharP K p] (u : K) {f : K[X]}
    (deg : f.natDegree ≤ 2*(p-1)) :
    (taylor u f).coeff (p-1) = f.coeff (p-1) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have small : (f %ₘ X^p).natDegree ≤ p-1 := by
    have ne : (X:K[X])^p ≠ 1 := by
      intro e
      have h := congrArg natDegree e
      rw [natDegree_X_pow,natDegree_one] at h
      omega
    have h := natDegree_modByMonic_lt f (monic_X_pow _) ne
    rw [natDegree_X_pow] at h
    omega
  have bound : (f /ₘ X^p).natDegree < p-1 := by
    rw [natDegree_divByMonic _ (monic_X_pow _),natDegree_X_pow]
    omega
  have eq : f = f %ₘ X^p + X^p * (f /ₘ X^p) := (modByMonic_add_div _ _).symm
  conv_lhs => rw [eq]
  conv_rhs => rw [eq]
  rw [map_add,coeff_add,coeff_add,translate_top u small,taylor_mul,taylor_X_pow,
    add_pow_char _ _ p,add_mul,coeff_add,coeff_X_pow_mul',coeff_X_pow_mul',
    ite_eq_right (by omega),ite_eq_right (by omega),← C_pow,coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt ((natDegree_taylor _ _).trans_lt bound),mul_zero,add_zero]

/-- The coefficient of degree 2s in the s-th power of the Legendre cubic.
For p = 2s+1 this is the Hasse invariant in the indicated coordinate. -/
def hasse (s : ℕ) (u : K) :=
  ((X * (X-1) * (X-C u)) ^ s).coeff (2*s)

theorem hasse_taylor [Fact p.Prime] [CharP K p] (eq : p = 2*s+1) (u : K) :
    hasse s u = (taylor u ((X * (X-1)) ^ s)).coeff s := by
  have bound : ((X * (X-1) * (X-C u)) ^ s).natDegree ≤ 2*(p-1) := by
    have one : (X-1:K[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1:K)
    have d : (X * (X-1) * (X-C u)).natDegree ≤ 3 := by
      refine natDegree_mul_le.trans ((add_le_add_left natDegree_mul_le _).trans ?_)
      rw [natDegree_X,one,natDegree_X_sub_C]
    rw [natDegree_pow]
    exact (Nat.mul_le_mul_left s d).trans (by omega)
  have h := translate_coeff (p := p) u bound
  rw [show p-1 = 2*s by omega] at h
  rw [hasse,← h,mul_pow,taylor_mul,taylor_pow u (X-C u),taylor_X_sub_C,two_mul,coeff_mul_X_pow]

end ArithmeticLine.Legendre
