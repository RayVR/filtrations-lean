import Mathlib

/-!
# A bounded angular measure

Reflection and doubling determine the mass of a sector.
No continuity hypothesis is necessary.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped NNReal ENNReal

namespace HeightGeometry.Angles

theorem forced (f : ℝ → ℝ) (bounds : ∀ t, 0 ≤ f t ∧ f t ≤ 1)
    (reflect : ∀ t ∈ Icc 0 π, f t + f (π-t) = 1 / 2)
    (twice : ∀ t ∈ Ico 0 (π / 2), f (2*t) = 2 * f t)
    (t : ℝ) (ht : t ∈ Icc 0 π) : f t = t / (2*π) := by
  let d (s : ℝ) := f s - s / (2*π)
  have pos := pi_pos
  have split (s : ℝ) (hs : s ∈ Icc 0 π) : d (π-s) = -d s := by
    have one : π / (2*π) = 1/2 := by field_simp
    unfold d
    rw [sub_div]
    linarith only [one,reflect s hs]
  have dbl (s : ℝ) (hs : s ∈ Ico 0 (π/2)) : d (2*s) = 2*d s := by
    unfold d
    rw [twice s hs]
    ring
  have grow (s : ℝ) (hs : s ∈ Icc 0 π) :
      ∃ u ∈ Icc 0 π, |d u| = 2 * |d s| := by
    rcases lt_trichotomy s (π/2) with lt|eq|gt
    · exact ⟨2*s,⟨by linarith [hs.1],by linarith⟩,by rw [dbl _ ⟨hs.1,lt⟩,abs_mul,abs_two]⟩
    · have E := split s hs
      rw [show π-s=s by linarith] at E
      exact ⟨s,hs,by rw [show d s = 0 by linarith,abs_zero,mul_zero]⟩
    refine ⟨2*(π-s),⟨by linarith [hs.2],by linarith⟩,?_⟩
    rw [dbl _ ⟨by linarith [hs.2],by linarith⟩,split s hs,abs_mul,abs_two,abs_neg]
  have bound (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 π) : 2^n * |d s| ≤ 1 := by
    induction n generalizing s with
    | zero =>
      have l := div_nonneg hs.1 (show 0 ≤ 2*π by positivity)
      have u : s / (2*π) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith [hs.2])
      rw [pow_zero,one_mul,abs_le]
      unfold d
      constructor <;> linarith [(bounds s).1,(bounds s).2]
    | succ n ih =>
      obtain ⟨u,hu,e⟩ := grow s hs
      rw [pow_succ,mul_assoc,← e]
      exact ih u hu
  by_contra ne
  have dp : 0 < |d t| := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,h⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ) < 2 by norm_num)).eventually (eventually_gt_atTop (1/|d t|))).exists
  exact (bound n t ht).not_gt ((div_lt_iff₀ dp).mp h)

end HeightGeometry.Angles
