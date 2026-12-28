import Filtrations.Arithmetic.Columns
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-!
# A price test for an arithmetic column functional

Give column i a real price zᵢ. The maximum of the entropy score plus
the price of the column totals has a closed formula. Each row attains
it at probabilities proportional to |vⱼᵢ| exp zᵢ.
-/

noncomputable section
open Finset Real

namespace Filtrations.Arithmetic

variable {ρ κ : Type*} [Fintype ρ] [Fintype κ]

def mass (v : Matrix ρ κ ℤ) (z : κ → ℝ) (j : ρ) : ℝ :=
  ∑ i, |(v j i : ℝ)| * exp (z i)

def logMass (v : Matrix ρ κ ℤ) (z : κ → ℝ) : ℝ :=
  ∑ j, log (mass v z j)

variable {v : Matrix ρ κ ℤ} {w : ρ → κ → ℝ}

omit [Fintype ρ] in
theorem mass_pos (hv : ∀ j, ∃ i, v j i ≠ 0) (z : κ → ℝ) (j : ρ) :
    0 < mass v z j := by
  obtain ⟨i,hi⟩ := hv j
  apply sum_pos' (fun i _ => mul_nonneg (abs_nonneg _) (exp_pos _).le)
  exact ⟨i,mem_univ i, mul_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hi)) (exp_pos _)⟩

omit [Fintype ρ] in
theorem Allocation.rows_nonzero (hw : Allocation v w) (j : ρ) : ∃ i, v j i ≠ 0 := by
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero ((hw.row j).trans_ne one_ne_zero)
  exact ⟨i, fun h => hi (hw.support j i h)⟩

private theorem entry_le {a x m : ℝ} (z : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x)
    (h : a = 0 → x = 0) (hm : 0 < m) :
    x * log a + negMulLog x + x * z ≤ x * log m + a * exp z / m - x := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa using div_nonneg (mul_nonneg ha (exp_pos z).le) hm.le
  have ha' : 0 < a := ha.lt_of_ne (fun e => hx.ne' (h e.symm))
  have ht := div_pos (mul_pos ha' (exp_pos z)) hm
  have hl := log_le_sub_one_of_pos (div_pos ht hx)
  rw [log_div ht.ne' hx.ne', log_div (mul_pos ha' (exp_pos z)).ne' hm.ne',
    log_mul ha'.ne' (exp_pos z).ne', log_exp] at hl
  have hb := mul_le_mul_of_nonneg_left hl hx.le
  rw [mul_sub, mul_sub _ (_ / x) 1, mul_div_cancel₀ _ hx.ne'] at hb
  unfold negMulLog
  linarith

private theorem entry_eq {a m : ℝ} (z : ℝ) (ha : 0 ≤ a) (hm : 0 < m) :
    let x := a * exp z / m
    x * log a + negMulLog x + x * z = x * log m := by
  dsimp
  rcases ha.eq_or_lt with rfl | ha
  · simp
  unfold negMulLog
  rw [log_div (mul_pos ha (exp_pos z)).ne' hm.ne',
    log_mul ha.ne' (exp_pos z).ne', log_exp]
  ring

private theorem expand_score (v : Matrix ρ κ ℤ) (w : ρ → κ → ℝ) (z : κ → ℝ) :
    score v w + ∑ i, column w i * z i =
      ∑ j, ∑ i, (w j i * log |(v j i : ℝ)| + negMulLog (w j i) + w j i * z i) := by
  simp only [score, column, sum_add_distrib, sum_mul]
  rw [sum_comm (f := fun i j => w j i * z i)]

/-- The Gibbs inequality with unequal weights and zero entries. -/
theorem Allocation.gibbs (hw : Allocation v w) (z : κ → ℝ) :
    score v w + ∑ i, column w i * z i ≤ logMass v z := by
  rw [expand_score]
  apply sum_le_sum
  intro j _
  have hm := mass_pos hw.rows_nonzero z j
  refine (sum_le_sum (s := univ) fun i _ =>
    entry_le (z i) (abs_nonneg (v j i : ℝ)) (hw.nonneg j i)
      (fun h => hw.support j i (Int.cast_eq_zero.mp (abs_eq_zero.mp h))) hm).trans_eq ?_
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_div, hw.row]
  change 1 * log (mass v z j) + mass v z j / mass v z j - 1 = log (mass v z j)
  rw [one_mul, div_self hm.ne', add_sub_cancel_right]

/-- There is an exact maximizer at each price, even for a sparse matrix. -/
theorem attain_logMass (hv : ∀ j, ∃ i, v j i ≠ 0) (z : κ → ℝ) :
    ∃ w, Allocation v w ∧ score v w + ∑ i, column w i * z i = logMass v z := by
  let q (j : ρ) (i : κ) := |(v j i : ℝ)| * exp (z i) / mass v z j
  have hq : Allocation v q := by
    constructor
    · exact fun j i => div_nonneg (mul_nonneg (abs_nonneg _) (exp_pos _).le)
        (mass_pos hv z j).le
    · intro j i he
      simp [q, he]
    · intro j
      unfold q
      rw [← sum_div]
      exact div_self (mass_pos hv z j).ne'
  refine ⟨q,hq,?_⟩
  rw [expand_score]
  apply sum_congr rfl
  intro j _
  calc
    _ = ∑ i, q j i * log (mass v z j) := sum_congr rfl fun i _ =>
      entry_eq (z i) (abs_nonneg _) (mass_pos hv z j)
    _ = _ := by rw [← sum_mul, hq.row, one_mul]

variable {J : (κ → ℝ) → ℝ} {β : κ → ℝ} {Δ : Nat.Primes → ℝ}

/-- Every positive multiple of a change of shifts gives a bound on
the same prime losses. No differentiability of J is necessary. -/
theorem PrimeBound.price (h : PrimeBound v J β Δ) (P : Finset Nat.Primes)
    (γ : κ → ℝ) (t : ℝ) (ht : 0 < t) :
    loss (J β) Δ P + t * (J β - J γ) ≤ logMass v (t • (β - γ)) := by
  obtain ⟨w,hw,hs,hb⟩ := (primeBound_iff ..).mp h
  refine (add_le_add (hb P) ?_).trans (hw.gibbs _)
  have hi : ∑ i, column w i * (t • (β - γ)) i =
      -t * ∑ i, column w i * (γ i - β i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [hi, neg_mul, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith [hs γ]) ht.le

/-- At zero price the result is the numerical row bound on integer matrices. -/
theorem PrimeBound.row_bound (h : PrimeBound v J β Δ) (P : Finset Nat.Primes) :
    loss (J β) Δ P ≤ ∑ j, log (∑ i, |(v j i : ℝ)|) := by
  simpa [logMass, mass] using h.price P β 1 zero_lt_one

end Filtrations.Arithmetic
