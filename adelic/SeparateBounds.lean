import ProductShares

/-!
# Convert the product test into separate height bounds

If the common height coefficient were zero, some factor
would have positive mass and zero height coefficient.
A sharp test on that factor must have positive excess.
-/

open Finset
namespace JetGeometry

theorem separate_bounds {ι : Type} [Fintype ι] {l b : ℝ} {r e a : ι → ℝ}
    (ln : 0 ≤ l) (rn : ∀ i, 0 ≤ r i) (en : ∀ i, 0 ≤ e i)
    (sum : ∑ i, r i = 1-l) (matchRate : ∀ i, r i * a i = l * (1-a i))
    (nonzero : ∀ i, a i = 0 → e i ≠ 0) (bound : ∑ i, r i * e i ≤ l * b) :
    ∃ c : ι → ℝ, (∀ i, (1-a i) * e i ≤ a i * c i) ∧ ∑ i, c i ≤ b := by
  have pos : 0 < l := by
    by_contra! neg
    have zero := le_antisymm neg ln
    have all (i : ι) : r i = 0 := by
      have le := (single_le_sum (f := fun j => r j * e j)
        (fun j _ => mul_nonneg (rn j) (en j)) (mem_univ i)).trans bound
      rw [zero,zero_mul] at le
      have eq := le_antisymm le (mul_nonneg (rn i) (en i))
      by_contra nz
      have na : a i = 0 := by
        have h := matchRate i
        rw [zero,zero_mul] at h
        exact (mul_eq_zero.mp h).resolve_left nz
      exact nonzero i na ((mul_eq_zero.mp eq).resolve_left nz)
    simp [all,zero] at sum
  refine ⟨fun i => r i * e i / l,?_,?_⟩
  · intro i
    rw [← mul_div_assoc,le_div_iff₀ pos]
    exact le_of_eq (by linear_combination -(e i) * matchRate i)
  rw [← sum_div,div_le_iff₀ pos,mul_comm b]
  exact bound

end JetGeometry
