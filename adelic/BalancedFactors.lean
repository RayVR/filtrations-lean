import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced divisors

If every prime factor of n is at most N, split n into two
positive factors whose ratio lies between 1/N and N.
-/

namespace ArithmeticLine

private theorem balance_natural {N : ℕ} (one : 1 ≤ N) (m : ℕ) (pos : 0 < m)
    (bound : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ N) :
    ∃ u v : ℕ, u * v = m ∧ u ≤ N * v ∧ v ≤ N * u := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m = 1
    · exact ⟨1,1,by simp [h,one]⟩
    let p := m.minFac
    have prime : p.Prime := Nat.minFac_prime h
    have dvd : p ∣ m := Nat.minFac_dvd m
    have le := bound p prime dvd
    obtain ⟨n,eq⟩ := dvd
    have posn : 0 < n := Nat.pos_of_ne_zero (fun z => by simp [z] at eq; omega)
    have small : n < m := by
      rw [eq]
      exact lt_mul_of_one_lt_left posn prime.one_lt
    have factors (q : ℕ) (hq : q.Prime) (d : q ∣ n) :=
      bound q hq (d.trans (show n ∣ m by rw [eq]; exact dvd_mul_left _ _))
    obtain ⟨u,v,prod,a,b⟩ := ih n small posn factors
    rcases le_total u v with hv|hu
    · refine ⟨p*u,v,by rw [mul_assoc,prod,← eq],Nat.mul_le_mul le hv,?_⟩
      exact b.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ prime.pos))
    refine ⟨u,p*v,by rw [mul_left_comm,prod,← eq],?_,Nat.mul_le_mul le hu⟩
    exact a.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ prime.pos))

/-- A divisor of a primorial can be split within the same ratio bound. -/
theorem primorial_split {N : ℕ} (one : 1 ≤ N) {m : ℤ}
    (dvd : m ∣ (primorial N : ℤ)) :
    ∃ u v : ℤ, u * v = m ∧ |u| ≤ (N : ℤ) * |v| ∧ |v| ≤ (N : ℤ) * |u| := by
  have d : m.natAbs ∣ primorial N := by simpa using Int.natAbs_dvd_natAbs.mpr dvd
  have pos := Nat.pos_of_dvd_of_pos d (primorial_pos _)
  have bound (p : ℕ) (hp : p.Prime) (dp : p ∣ m.natAbs) : p ≤ N := by
    have mem := hp.mem_primeFactors (dp.trans d) (primorial_ne_zero _)
    rw [primeFactors_primorial] at mem
    exact (Nat.mem_primesLE.mp mem).1
  obtain ⟨u,v,prod,a,b⟩ := balance_natural one _ pos bound
  have eq : (u : ℤ)*v = |m| := by simpa using congrArg (Nat.cast : ℕ → ℤ) prod
  rcases le_total 0 m with h|h
  · refine ⟨u,v,eq.trans (abs_of_nonneg h),?_,?_⟩
    · simpa using (Int.ofNat_le.mpr a)
    · simpa using (Int.ofNat_le.mpr b)
  refine ⟨-(u : ℤ),v,by rw [neg_mul,eq,abs_of_nonpos h,neg_neg],?_,?_⟩
  · simpa using (Int.ofNat_le.mpr a)
  · simpa using (Int.ofNat_le.mpr b)

private theorem thirds_aux {u v N m : ℕ} (prod : u * v = m) (bound : N^3 ≤ m)
    (le : u ≤ N*v) : u^3 ≤ m^2 := by
  have h : (u^3)^2 ≤ (m^2)^2 := by
    calc (u^3)^2 = (u*u)^3 := by ring
         _ ≤ (N*m)^3 := Nat.pow_le_pow_left (by
           rw [← prod,mul_comm u v,← mul_assoc]
           exact Nat.mul_le_mul_right u le) _
         _ = N^3*m^3 := mul_pow _ _ _
         _ ≤ m*m^3 := Nat.mul_le_mul_right _ bound
         _ = (m^2)^2 := by ring
  nlinarith

private theorem thirds_natural (m : ℕ) (pos : 0 < m) :
    ∃ p u v : ℕ, p * (u*v) = m ∧ (p = 1 ∨ p.Prime) ∧ u^3 ≤ m^2 ∧ v^3 ≤ m^2 := by
  by_cases big : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ m ≤ p^3
  · obtain ⟨p,hp,⟨v,eq⟩,bound⟩ := big
    refine ⟨p,1,v,by rw [one_mul,← eq],Or.inr hp,by simpa using Nat.one_le_pow 2 m pos,?_⟩
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hp.pos 3)
    calc p^3*v^3 = m^3 := by rw [← mul_pow,← eq]
         _ = m*m^2 := by ring
         _ ≤ p^3*m^2 := Nat.mul_le_mul_right _ bound
  let N := Nat.findGreatest (fun n => n^3 ≤ m) m
  have one : 1 ≤ N := Nat.le_findGreatest pos (by simpa)
  have bound : N^3 ≤ m := Nat.findGreatest_spec (P := fun n => n^3 ≤ m) pos (by simpa)
  have max (p : ℕ) (hp : p.Prime) (d : p ∣ m) : p ≤ N :=
    Nat.le_findGreatest (Nat.le_of_dvd pos d) (le_of_not_ge (fun h => big ⟨p,hp,d,h⟩))
  obtain ⟨u,v,prod,ub,vb⟩ := balance_natural one m pos max
  exact ⟨1,u,v,by rw [one_mul,prod],Or.inl rfl,thirds_aux prod bound ub,
    thirds_aux ((mul_comm v u).trans prod) bound vb⟩

/-- Remove at most one large prime. Both remaining factors have
at most two thirds of the original logarithmic size. -/
theorem thirds_integer (m : ℤ) :
    ∃ p u v : ℤ, p * (u*v) = m ∧ (p = 1 ∨ Prime p) ∧ |u|^3 ≤ |m|^2 ∧ |v|^3 ≤ |m|^2 := by
  by_cases z : m = 0
  · exact ⟨1,0,0,by simp [z],Or.inl rfl,by simp [z],by simp [z]⟩
  obtain ⟨p,u,v,h,q,a,b⟩ := thirds_natural m.natAbs (Int.natAbs_pos.mpr z)
  refine ⟨p,m.sign*u,v,?_,q.imp (fun e => by rw [e,Nat.cast_one])
    Nat.prime_iff_prime_int.mp,?_,?_⟩
  · rw [mul_assoc,mul_left_comm,← Nat.cast_mul,← Nat.cast_mul,h,Int.sign_mul_natAbs]
  · have t : |m.sign| = 1 := by simpa using congrArg (Nat.cast : ℕ → ℤ) (Int.natAbs_sign_of_ne_zero z)
    rw [abs_mul,t,one_mul]
    simpa using (Int.ofNat_le.mpr a)
  simpa using (Int.ofNat_le.mpr b)

end ArithmeticLine
