import CoprimeBlocks
import PrimeOverlap

/-!
# A multiplier with little mass in each tested divisor

Arrange the coprime factors in a square. Each row has
the desired total logarithm up to the same error, and
each prime occurs in at most one entry. Choose the row
of least total overlap with the prescribed tests.
-/

noncomputable section
open Filter Topology Finset
namespace JetGeometry

private theorem row_end {d i l : ℕ} (hi : i < d) (hl : l < d) :
    i*d+l < d*d :=
  (show i*d+l < (i+1)*d by rw [Nat.succ_mul]; omega).trans_le
    (Nat.mul_le_mul_right _ hi)

private theorem distinct_rows {d i l a b : ℕ} (ne : i ≠ l) (ha : a < d) (hb : b < d) :
    i*d+a ≠ l*d+b := by
  rcases ne.lt_or_gt with lt|gt
  · have le := Nat.mul_le_mul_right d lt
    rw [Nat.succ_mul] at le
    omega
  have le := Nat.mul_le_mul_right d gt
  rw [Nat.succ_mul] at le
  omega

theorem diffuse_stage {k j : ℕ} (pos : 0 < j) (fit : j*j*(j*j) ≤ k)
    (M : ℕ → ℕ) (hm : ∀ i, 0 < M i) {a : ℝ} (ha : 0 ≤ a) :
    ∃ n : ℕ, 0 < n ∧ (∃ q : ℕ, n = 1 + k.factorial * q) ∧
      a ≤ Real.log n ∧
      Real.log n ≤ a + (j*j : ℕ) * (Real.log 3 + 2 * Real.log k.factorial) ∧
      (∀ p : ℕ, p.Prime → ∀ e : ℕ, Real.log (Nat.gcd (p^e) n) ≤
        a / (j*j : ℕ) + (Real.log 3 + 2 * Real.log k.factorial)) ∧
      ∀ l < j, Real.log ((M l).gcd n) / Real.log (M l) ≤ 1 / j := by
  let d := j*j
  have dp : 0 < d := Nat.mul_pos pos pos
  let b := Real.log 3 + 2 * Real.log k.factorial
  have b0 : 0 ≤ b := add_nonneg (Real.log_nonneg (by norm_num))
    (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast Nat.factorial_pos k)))
  obtain ⟨f,size,cop⟩ := coprime_blocks k (a := a/d) (by positivity)
  let row (i l) := f (i*d+l)
  let N (i) := ∏ l ∈ range d, row i l
  have end' (i) (hi : i ∈ range d) (l) (hl : l ∈ range d) : i*d+l < k :=
    (row_end (mem_range.mp hi) (mem_range.mp hl)).trans_le fit
  have dis : ∀ i ∈ range d, ∀ l ∈ range d, i ≠ l → (N i).Coprime (N l) := by
    intro i hi l hl ne
    refine Nat.coprime_prod_left_iff.mpr fun x hx =>
      Nat.coprime_prod_right_iff.mpr fun y hy => ?_
    exact cop _ (end' i hi x hx) _ (end' l hl y hy)
      (distinct_rows ne (mem_range.mp hx) (mem_range.mp hy))
  obtain ⟨i,hi,overlap⟩ := coprime_choice pos M hm dis
  have hrow (l) (hl : l ∈ range d) := size _ (end' i hi l hl)
  have rp (l) (hl : l ∈ range d) : 0 < row i l := (hrow _ hl).1
  have np : 0 < N i := prod_pos rp
  have logs : Real.log (N i) = ∑ l ∈ range d, Real.log (row i l) := log_nat_prod rp
  have mult : (d : ℝ) * (a/d) = a := mul_div_cancel₀ _ (by positivity)
  refine ⟨N i,np,?_,?_,?_,?_,fun l hl => overlap _ (mem_range.mpr hl)⟩
  · have mod : N i ≡ 1 [MOD k.factorial] := by
      simpa using Nat.ModEq.prod (f := row i) (g := fun _ => 1) (s := range d)
        (fun l hl => (hrow l hl).2.1)
    obtain ⟨q,eq⟩ := (Nat.modEq_iff_dvd' (show 1 ≤ N i from np)).mp mod.symm
    exact ⟨q,by omega⟩
  · rw [logs]
    have low := sum_le_sum (s := range d) (f := fun _ => a/d)
      (g := fun l => Real.log (row i l)) (fun l hl => (hrow l hl).2.2.1)
    simpa only [sum_const,card_range,nsmul_eq_mul,mult] using low
  · rw [logs]
    have high := sum_le_sum (s := range d) (g := fun _ => a/d + b)
      (f := fun l => Real.log (row i l)) (fun l hl => (hrow l hl).2.2.2)
    simpa only [sum_const,card_range,nsmul_eq_mul,mul_add,mult,b] using high
  intro p hp e
  refine prime_overlap (add_nonneg (by positivity) b0) rp
    (fun l hl => (hrow l hl).2.2.2) ?_ hp e
  intro x hx y hy ne
  exact cop _ (end' i hi x hx) _ (end' i hi y hy) (by omega)

end JetGeometry
