import AlphabetDistance

/-!
# Compare two continuous tests by large powers

Round the ratio of the two entropies to choose the second
block length. The loss in the exponent stays bounded.
The resulting error tends to zero after normalization.
-/

noncomputable section
open Real Filter Topology
namespace HeightGeometry.Entropy

theorem near_power {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (m : ℕ) :
    ∃ n : ℕ, |m*a - n*b| ≤ b ∧ |√n - √m * √(a/b)| ≤ 1 := by
  let r := m * (a/b)
  have pos : 0 ≤ r := by unfold r; positivity
  let n := ⌊r⌋₊
  have lo : (n:ℝ) ≤ r := Nat.floor_le pos
  have hi : r < (n:ℝ) + 1 := Nat.lt_floor_add_one r
  refine ⟨n,?_,?_⟩
  · have e : m*a - n*b = (r-n)*b := by unfold r; field_simp
    rw [e,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr lo) hb.le)]
    exact mul_le_of_le_one_left hb.le (by linarith)
  rw [← Real.sqrt_mul (by positivity : (0:ℝ) ≤ m),
    abs_of_nonpos (sub_nonpos.mpr (Real.sqrt_le_sqrt lo)),neg_sub]
  apply sub_le_iff_le_add.mpr
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n by positivity),Real.sqrt_nonneg n]

theorem powers_identify {a b B : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hB : 0 ≤ B)
    (f g : ℝ → ℝ)
    (l : ∀ t u, |g t - g u| ≤ |t-u| * B)
    (h : ∀ t (m n : ℕ), |f (t*√m) - g (t*√n)| ≤ |t| * (2*√(log 2 + |m*a - n*b|)))
    (t : ℝ) : f t = g (t*√(a/b)) := by
  have large := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have z := (large.const_div_atTop |t|).mul_const (2*√(log 2+b)+B)
  rw [zero_mul] at z
  refine sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto z ?_))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  obtain ⟨n,w,u⟩ := near_power ha hb m
  let s := t / √m
  have e : s * √m = t := div_mul_cancel₀ _ (by positivity)
  have d : |s*√n - t*√(a/b)| ≤ |s| := by
    rw [← e,mul_assoc,← mul_sub,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) u
  have c := h s m n
  rw [e] at c
  change _ ≤ |t| / √m * _
  rw [show |t| / √m = |s| by unfold s; rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg m)]]
  refine (abs_sub_le _ (g (s*√n)) _).trans ?_
  rw [mul_add]
  exact add_le_add (c.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add_right w _)) zero_le_two)
    (abs_nonneg _))) ((l _ _).trans (mul_le_mul_of_nonneg_right d hB))

end HeightGeometry.Entropy
