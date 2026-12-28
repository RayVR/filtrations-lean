import Filtrations.Information.Partitions
import Mathlib.Algebra.BigOperators.Field

/-!
# Two ways to sample a pair of cells

The reference law samples two outcomes independently within a common cell.
The likelihood ratio changes this law to one that first samples a joint cell.
-/

noncomputable section
open Classical Finset

namespace Filtrations.Observation

variable {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)

/-- Draw an outcome from the cell of i. -/
def within (X : Observation Ω) (i a : Ω) : ℝ :=
  if X.same i a then p a / X.mass p i else 0

/-- Draw the second outcome from the common cell of the first. -/
def reference (T : Observation Ω) (a b : Ω) : ℝ := p a * within p T a b

/-- The ratio of joint to conditionally independent cell probabilities. -/
def ratio (X Y T : Observation Ω) (a b : Ω) : ℝ :=
  joint p X Y a b * T.mass p a / (X.mass p a * Y.mass p b)

variable (hp : ∀ i, 0 < p i)
include hp

theorem within_sum (X : Observation Ω) (i : Ω) : ∑ a, within p X i a = 1 := by
  have he : ∀ a, within p X i a = (if X.same i a then p a else 0) / X.mass p i := by
    intro a
    simp [within, ite_div]
  simp_rw [he]
  rw [← sum_div]
  exact div_self (mass_pos p hp X i).ne'

theorem reference_sum (T : Observation Ω) : ∑ a, ∑ b, reference p T a b = ∑ i, p i := by
  simp only [reference, ← mul_sum, within_sum p hp, mul_one]

theorem reference_pos {T : Observation Ω} {a b : Ω} (ht : T.same a b) :
    0 < reference p T a b := by
  rw [reference, within, if_pos ht]
  exact mul_pos (hp a) (div_pos (hp b) (mass_pos p hp T a))

theorem reference_nonneg (T : Observation Ω) (a b : Ω) : 0 ≤ reference p T a b := by
  by_cases ht : T.same a b
  · exact (reference_pos p hp ht).le
  · simp [reference, within, ht]

theorem ratio_nonneg (X Y T : Observation Ω) (a b : Ω) : 0 ≤ ratio p X Y T a b :=
  div_nonneg (mul_nonneg (joint_nonneg p hp X Y a b) (mass_pos p hp T a).le)
    (mul_pos (mass_pos p hp X a) (mass_pos p hp Y b)).le

theorem reweight {X Y T : Observation Ω} (hx : T ≤ X) (hy : T ≤ Y) (a b : Ω) :
    reference p T a b * ratio p X Y T a b =
      ∑ i, p i * within p X i a * within p Y i b := by
  unfold ratio joint
  rw [sum_mul, sum_div, mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases ha : X.same a i
  · by_cases hb : Y.same b i
    · have ht : T.same a b := same_trans (coarsen hx ha) (same_symm (coarsen hy hb))
      rw [if_pos (And.intro ha hb), reference, within, if_pos ht, within, if_pos (same_symm ha),
        within, if_pos (same_symm hb), mass_eq p ha, mass_eq p hb]
      have ht' := (mass_pos p hp T a).ne'
      have hx' := (mass_pos p hp X i).ne'
      have hy' := (mass_pos p hp Y i).ne'
      field_simp
      ring
    · have hnb : ¬Y.same i b := fun h => hb (same_symm h)
      simp [hb, within, hnb]
  · have hna : ¬X.same i a := fun h => ha (same_symm h)
    simp [ha, within, hna]

/-- Reweight any statistic that is constant on each product of two cells. -/
theorem reweight_sum {X Y T : Observation Ω} (hx : T ≤ X) (hy : T ≤ Y)
    (f : Ω → Ω → ℝ) (hf : ∀ a b i, X.same a i → Y.same b i → f a b = f i i) :
    ∑ a, ∑ b, reference p T a b * ratio p X Y T a b * f a b = ∑ i, p i * f i i := by
  have he (a b : Ω) : reference p T a b * ratio p X Y T a b * f a b =
      ∑ i, (p i * f i i) * within p X i a * within p Y i b := by
    rw [reweight p hp hx hy, sum_mul]
    apply sum_congr rfl
    intro i _
    by_cases ha : X.same i a
    · by_cases hb : Y.same i b
      · rw [hf a b i (same_symm ha) (same_symm hb)]
        ring
      · simp [within, hb]
    · simp [within, ha]
  simp_rw [he]
  calc
    _ = ∑ a, ∑ i, (p i * f i i) * within p X i a := by
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      simp only [← mul_sum, within_sum p hp, mul_one]
    _ = _ := by
      rw [sum_comm]
      simp only [← mul_sum, within_sum p hp, mul_one]

end Filtrations.Observation
