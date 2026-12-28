import CoprimeChoices

/-!
# Many coprime integers of approximately equal log size

Take the numbers 1 + i q with 1 ≤ i ≤ k and k! dividing q.
A common prime divides the difference of the indices, so it
would divide q. The common factor q sets the desired scale.
-/

noncomputable section
open Filter Topology Finset
namespace JetGeometry

private theorem step_coprime {q k i j : ℕ} (base : k.factorial ∣ q)
    (lt : i < j) (top : j ≤ k) : (1+i*q).Coprime (1+j*q) := by
  apply Nat.coprime_of_dvd'
  intro p hp l r
  have diff : p ∣ (j-i) * q := by
    simpa [Nat.sub_mul,Nat.add_sub_add_left] using Nat.dvd_sub r l
  have dv : p ∣ q := (hp.dvd_mul.mp diff).elim
    (fun h => h.trans ((Nat.dvd_factorial (by omega : 0 < j-i) (by omega : j-i ≤ k)).trans base)) id
  exact (Nat.dvd_add_iff_left (dv.trans (Nat.dvd_mul_left q i))).mpr l

theorem coprime_blocks (k : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∃ f : ℕ → ℕ,
      (∀ i < k, 0 < f i ∧ f i ≡ 1 [MOD k.factorial] ∧
        a ≤ Real.log (f i) ∧ Real.log (f i) ≤ a + (Real.log 3 + 2*Real.log k.factorial)) ∧
      ∀ i < k, ∀ j < k, i ≠ j → (f i).Coprime (f j) := by
  let b := ⌈Real.exp a⌉₊
  let q := k.factorial * b
  have base : k.factorial ∣ q := Nat.dvd_mul_right _ _
  refine ⟨fun i => 1 + (i+1) * q,?_,?_⟩
  · intro i hi
    have pos : 0 < 1 + (i+1)*q := by positivity
    have mod : 1 + (i+1)*q ≡ 1 [MOD k.factorial] := by
      symm
      rw [Nat.modEq_iff_dvd' (by omega),Nat.add_sub_cancel_left]
      exact base.trans (Nat.dvd_mul_left _ _)
    refine ⟨pos,mod,?_⟩
    have hi' : (i:ℝ) + 1 ≤ k.factorial := by
      exact_mod_cast ((show i+1 ≤ k from hi).trans (Nat.self_le_factorial k))
    have f1 : (1:ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
    have one := Real.one_le_exp_iff.mpr ha
    have lb : Real.exp a ≤ (b:ℝ) := Nat.le_ceil _
    have ub : (b:ℝ) ≤ 2 * Real.exp a := by
      linarith only [one,Nat.ceil_lt_add_one (Real.exp_pos a).le]
    have p : (1:ℝ) ≤ ((i:ℝ)+1)*k.factorial := one_le_mul_of_one_le_of_one_le
      (by simp) f1
    constructor
    · rw [Real.le_log_iff_exp_le (by positivity)]
      simp only [q,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
      linarith only [mul_le_mul_of_nonneg_right p (show 0 ≤ (b:ℝ) by positivity),lb]
    have le : ((1 + (i+1)*q : ℕ) : ℝ) ≤ Real.exp a * (3 * (k.factorial : ℝ)^2) := by
      simp only [q,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
      have rhs : 1 ≤ (k.factorial:ℝ)^2 * Real.exp a :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ f1) one
      have lhs := mul_le_mul hi' (mul_le_mul_of_nonneg_left ub
        (show 0 ≤ (k.factorial:ℝ) by positivity)) (by positivity) (by positivity)
      linarith only [lhs,rhs]
    have high := Real.log_le_log (by positivity) le
    rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat] at high
    exact high
  intro i hi j hj ne
  rcases ne.lt_or_gt with lt|gt
  · exact step_coprime base (Nat.succ_lt_succ lt) hj
  exact (step_coprime base (Nat.succ_lt_succ gt) hi).symm

end JetGeometry
