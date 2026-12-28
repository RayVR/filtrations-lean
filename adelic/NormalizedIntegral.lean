import Mathlib

/-!
# Normalized integration below degree 2p−1

The sole obstruction is the coefficient of X^(p−1).
Two values remove the freedom to add a constant or X^p.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {K : Type} [Field K] {p s : ℕ}

open Finset
variable [CharP K p]

/-- In the range below 2p the only positive exponent divisible by p is p. -/
private theorem only_power {j : ℕ} (pos : 0 < j) (small : j < 2*p)
    (zero : (j:K) = 0) : j = p :=
  Nat.eq_of_dvd_of_lt_two_mul pos.ne' ((CharP.cast_eq_zero_iff K p j).mp zero) small

/-- Integrate all terms below degree 2p−1, with the two endpoint
values fixed to zero. -/
theorem integrate_below (pos : 0 < p) {N : ℕ} (mid : p ≤ N) (small : N < 2*p)
    {f : K[X]} (deg : f.natDegree < N) (zero : f.coeff (p-1) = 0) :
    ∃ H : K[X], H.natDegree ≤ N ∧ H.eval 0 = 0 ∧ H.eval 1 = 0 ∧ derivative H = f := by
  let t (j : ℕ) := C (f.coeff j / (↑(j+1) : K)) * X^(j+1)
  let J := ∑ j ∈ range N, t j
  have size : J.natDegree ≤ N := by
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).trans_le (mem_range.mp hj))
  have z : J.eval 0 = 0 := by simp [J,eval_finsetSum,t]
  have d : derivative J = f := by
    unfold J
    rw [derivative_sum]
    refine (sum_congr rfl ?_).trans (f.as_sum_range_C_mul_X_pow' deg).symm
    intro j hj
    have le := mem_range.mp hj
    unfold t
    rw [derivative_C_mul,derivative_X_pow,Nat.add_sub_cancel,← mul_assoc,← map_mul]
    by_cases h : ((j+1:ℕ):K) = 0
    · have e := only_power (p := p) (Nat.succ_pos j) (by omega) h
      rw [show j = p-1 by omega,zero,zero_div,zero_mul]
    rw [div_mul_cancel₀ _ h]
  refine ⟨J-C (J.eval 1)*X^p,(natDegree_sub_le _ _).trans (max_le size
    ((natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).trans_le mid))),?_,?_,?_⟩
  · simp [z,pos.ne']
  · simp
  rw [map_sub,d,derivative_C_mul,derivative_X_pow,CharP.cast_eq_zero K p,
    map_zero,zero_mul,mul_zero,sub_zero]

private theorem constant_or_power {H : K[X]} (bound : H.natDegree < 2*p)
    (z : H.eval 0 = 0) (der : derivative H = 0) : H = C (H.coeff p) * X^p := by
  ext j
  rw [coeff_C_mul,coeff_X_pow]
  by_cases e : j = p
  · simp [e]
  rw [ite_eq_right e,mul_zero]
  cases j with
  | zero => rw [coeff_zero_eq_eval_zero,z]
  | succ i =>
    by_cases le : i+1 < 2*p
    · have h := coeff_derivative H i
      rw [der,coeff_zero,← Nat.cast_succ] at h
      exact (mul_eq_zero.mp h.symm).resolve_right (fun he => e (only_power (Nat.succ_pos i) le he))
    exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- The derivative and the two endpoint values determine the correction. -/
theorem integral_unique {H J : K[X]} (h : H.natDegree < 2*p) (j : J.natDegree < 2*p)
    (z : H.eval 0 = J.eval 0) (o : H.eval 1 = J.eval 1) (d : derivative H = derivative J) :
    H = J := by
  have bound := (natDegree_sub_le H J).trans_lt (max_lt h j)
  have eq := constant_or_power bound (by rw [eval_sub,z,sub_self]) (by rw [map_sub,d,sub_self])
  have f := congrArg (eval 1) eq
  simp only [eval_sub,o,sub_self,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one] at f
  rw [← f,map_zero,zero_mul] at eq
  exact sub_eq_zero.mp eq

end ArithmeticLine.Legendre
