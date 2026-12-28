import PowerSums

/-!
# What a relation among the bases can change

The independent bases 2 and 3 give the full rate log 3.
For the dependent bases 2, 8 and 16 the polynomial has a repeated
factor. The rate is log 8, although the largest base is 16.
-/

noncomputable section

open Filter Topology UniqueFactorizationMonoid

namespace ArithmeticLine

theorem two_three_limit :
    Tendsto (fun n : ℕ => Real.log ((radical (1 + 2^n + 3^n : ℕ) : ℕ) : ℝ) / n)
      atTop (𝓝 (Real.log 3)) := by
  let p : Fin 2 → ℕ := ![2,3]
  have pr : ∀ j, (p j).Prime := by intro j; fin_cases j <;> norm_num [p]
  have inj : Function.Injective p := by intro i j; fin_cases i <;> fin_cases j <;> simp [p]
  have mx : ∀ j, p j ≤ p 1 := by intro j; fin_cases j <;> norm_num [p]
  simpa [Fin.sum_univ_two,p,add_assoc] using prime_sum_limit pr inj 1 mx

/-- The extra factor 1 + 2^n adds no new prime. -/
theorem dependent_radical (n : ℕ) :
    radical (1 + 2^n + 8^n + 16^n : ℕ) = radical (1 + 8^n : ℕ) := by
  have prod : 1 + 2^n + 8^n + 16^n = (1 + 2^n) * (1 + 8^n : ℕ) := by
    rw [show (16 : ℕ) = 2 * 8 by norm_num,mul_pow]
    ring
  have d : (1 + 2^n : ℕ) ∣ 1 + 8^n := by
    have e : (8 : ℕ)^n = (2^n)^3 := by
      rw [← pow_mul,mul_comm, pow_mul]; norm_num
    rw [e]
    simpa only [one_pow] using (show Odd 3 by decide).nat_add_dvd_pow_add_pow 1 (2^n)
  rw [prod]
  apply Nat.dvd_antisymm
  · have h : (1+2^n)*(1+8^n) ∣ (1+8^n : ℕ)^2 := by
      rw [pow_two]; exact mul_dvd_mul d (dvd_refl _)
    simpa only [radical_pow _ two_ne_zero] using radical_dvd_radical h (by positivity)
  exact radical_dvd_radical (dvd_mul_left _ _) (by positivity)

theorem dependent_limit :
    Tendsto (fun n : ℕ => Real.log ((radical (1 + 2^n + 8^n + 16^n : ℕ) : ℕ) : ℝ) / n)
      atTop (𝓝 (Real.log 8)) := by
  let p : Unit → ℕ := fun _ => 8
  have sep : Function.Injective fun e : Unit → ℕ => ∏ i, p i ^ e i := by
    intro d e eq
    funext i
    apply (pow_right_strictMono₀ (by norm_num : (1 : ℕ) < 8)).injective
    simpa [p,Subsingleton.elim i ()] using eq
  simpa [p,dependent_radical] using power_sum_limit (p := p) (by simp [p]) sep () (by simp [p])

end ArithmeticLine
