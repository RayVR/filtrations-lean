import TangentTest

/-!
# Normalization of the numerator and denominator

The coefficient of X^p in the numerator is one. Division by
X^p writes the infinitesimal correction as A + X^p B. The
restriction at infinity is equivalent to a bound on B.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {K : Type} [Field K] {p s : ℕ}

/-- The bound on the tangent polynomial gives a unique normalized pair
of corrections. -/
theorem split_correction (eq : p = 2*s+1) {H : K[X]} (bound : H.natDegree ≤ 3*s+1) :
    ∃ (A B : K[X]), A.natDegree < p ∧ B.natDegree ≤ s ∧ H = A + X^p * B := by
  have ne : (X:K[X])^p ≠ 1 := by
    intro e
    have h := congrArg natDegree e
    rw [natDegree_X_pow,natDegree_one] at h
    omega
  have size := natDegree_modByMonic_lt H (monic_X_pow p) ne
  rw [natDegree_X_pow] at size
  refine ⟨_,_,size,?_,(modByMonic_add_div H (X^p)).symm⟩
  rw [natDegree_divByMonic _ (monic_X_pow _),natDegree_X_pow]
  omega

theorem correction_bound (eq : p = 2*s+1) {A B : K[X]}
    (low : A.natDegree < p) (high : B.natDegree ≤ s) :
    (A + X^p * B).natDegree ≤ 3*s+1 := by
  apply (natDegree_add_le _ _).trans
  refine max_le (by omega) (natDegree_mul_le.trans ?_)
  rw [natDegree_X_pow]
  omega

/-- No scalar ambiguity remains once the top coefficient is fixed. -/
theorem correction_unique {A B A' B' : K[X]} (low : A.natDegree < p) (low' : A'.natDegree < p)
    (same : A + X^p*B = A' + X^p*B') : A = A' ∧ B = B' := by
  have e : A = A' := by
    ext j
    by_cases h : p ≤ j
    · rw [coeff_eq_zero_of_natDegree_lt (low.trans_le h),
        coeff_eq_zero_of_natDegree_lt (low'.trans_le h)]
    have t := congrArg (fun f : K[X] => f.coeff j) same
    simpa [coeff_X_pow_mul',h] using t
  rw [e,add_right_inj,mul_right_inj' (pow_ne_zero p X_ne_zero)] at same
  exact ⟨e,same⟩

end ArithmeticLine.Legendre
