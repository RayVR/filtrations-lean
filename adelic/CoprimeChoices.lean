import DivisorProfile

/-!
# Avoid a finite list of divisors

A fixed integer has total common log mass at most its
own log mass across any pairwise coprime family. Among
j² candidates, one therefore has overlap at most 1/j
with each of j tests. The tests need no upper bound.
-/

noncomputable section
open Filter Topology Finset
namespace JetGeometry

variable {s : Finset ℕ} {f : ℕ → ℕ}
  (pos : ∀ i ∈ s, 0 < f i)
  (cop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (f i).Coprime (f j))

include pos in
theorem log_nat_prod :
    Real.log (∏ i ∈ s, f i : ℕ) = ∑ i ∈ s, Real.log (f i) := by
  rw [Nat.cast_prod,Real.log_prod (fun i hi => Nat.cast_ne_zero.mpr (pos i hi).ne')]

include cop in
theorem log_gcd_sum (m : ℕ) (hm : 0 < m) :
    ∑ i ∈ s, Real.log (m.gcd (f i)) ≤ Real.log m := by
  let d := fun i => m.gcd (f i)
  have h (i : ℕ) : 0 < d i := Nat.gcd_pos_of_pos_left _ hm
  have dvd : ∏ i ∈ s, d i ∣ m :=
    prod_dvd_of_isRelPrime (fun i hi j hj ne =>
      Nat.coprime_iff_isRelPrime.mp ((cop i hi j hj ne).gcd_both m m))
      fun _ _ => Nat.gcd_dvd_left _ _
  rw [← log_nat_prod (f := d) (fun i _ => h i)]
  have p : 0 < ∏ i ∈ s, d i := prod_pos fun i _ => h i
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_of_dvd hm dvd)

theorem overlap_nonneg {m n : ℕ} (hm : 0 < m) :
    0 ≤ Real.log (m.gcd n) / Real.log m := by
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.gcd_pos_of_pos_left n hm))
    (Real.log_nonneg (by exact_mod_cast hm))

include cop in
theorem overlap_sum (m : ℕ) (hm : 0 < m) :
    ∑ i ∈ s, Real.log (m.gcd (f i)) / Real.log m ≤ 1 := by
  rw [← sum_div]
  have nonneg : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  rcases nonneg.eq_or_lt with eq | lt
  · simp [← eq]
  exact (div_le_iff₀ lt).mpr (by simpa using log_gcd_sum cop m hm)

theorem coprime_choice {j : ℕ} (hj : 0 < j) (M : ℕ → ℕ) (hm : ∀ i, 0 < M i)
    (cop : ∀ i ∈ range (j*j), ∀ l ∈ range (j*j), i ≠ l → (f i).Coprime (f l)) :
    ∃ i ∈ range (j*j), ∀ l ∈ range j,
      Real.log ((M l).gcd (f i)) / Real.log (M l) ≤ 1 / j := by
  let score (i l : ℕ) := Real.log ((M l).gcd (f i)) / Real.log (M l)
  have total : ∑ i ∈ range (j*j), ∑ l ∈ range j, score i l ≤
      ∑ _i ∈ range (j*j), (1 : ℝ) / j := by
    rw [sum_comm]
    refine le_trans (sum_le_sum (g := fun _ => (1 : ℝ))
      (fun l _ => overlap_sum cop (M l) (hm l))) ?_
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]
    have positive : (j:ℝ) ≠ 0 := by positivity
    field_simp
    exact le_rfl
  obtain ⟨i,hi,le⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr (by positivity)) total
  refine ⟨i,hi,fun l hl => le_trans ?_ le⟩
  exact single_le_sum (f := score i) (fun l _ => overlap_nonneg (hm l)) hl

end JetGeometry
