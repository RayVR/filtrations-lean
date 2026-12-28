import PrimeBudget

/-!
# The cost of a finite set of prime and depth pairs

A finite rectangle contains any such set. Sum the first
moments in its rows and compare them with the common
budget at the last depth of the rectangle.
-/

noncomputable section
open Filter Topology Finset
open scoped fwdDiff NNReal
namespace JetGeometry

variable {ι : Type} {f : ι → ℕ → ℝ} {b : ℝ}
    (zero : ∀ p, f p 0 = 0) (mono : ∀ p, Monotone (f p))
    (anti : ∀ p, Antitone (Δ_[1] (f p)))
    (bd : ∀ (s : Finset ι) (n : ℕ), ∑ p ∈ s, f p n ≤ b)

include zero mono anti bd in
theorem prime_mass_bound (s : Finset (ι × ℕ)) :
    ∑ j ∈ s, ((j.2:ℝ) + 1) * Depth.mass (f j.1) j.2 ≤ b := by
  classical
  let m := s.sup Prod.snd + 1
  let T := s.image Prod.fst
  have sub : s ⊆ T ×ˢ range m := by
    intro j hj
    exact mem_product.mpr ⟨mem_image_of_mem _ hj,mem_range.mpr (Nat.lt_succ_of_le (le_sup hj))⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub
    (fun j _ _ => mul_nonneg (by positivity) (Depth.mass_nonneg (anti j.1) j.2))) ?_
  rw [sum_product]
  refine le_trans (sum_le_sum fun p _ => ?_) (bd T m)
  dsimp only
  rw [Depth.partial_moment (zero p)]
  exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (Depth.slope_nonneg (mono p) _))

include zero mono anti bd in
theorem prime_widths {ε : ℝ} (pos : 0 < ε) {ν : ι → ℝ} {c : ℝ}
    (hl : 0 < c) (low : ∀ p, c ≤ ν p) :
    ∃ (r : ℝ≥0) (w : ι × ℕ → ℝ), 0 < r ∧ (∀ j, 0 ≤ w j) ∧
      (∀ s : Finset (ι × ℕ), ∑ j ∈ s, w j < ε) ∧
      ∀ j, (r:ℝ) * ν j.1 * w j = Depth.mass (f j.1) j.2 := by
  obtain ⟨r,large⟩ := exists_gt (max 0 (b / (ε * c)))
  obtain ⟨hr,cap⟩ := max_lt_iff.mp large
  lift r to ℝ≥0 using hr.le
  let w := fun j : ι × ℕ =>
    Depth.mass (f j.1) j.2 / ((r : ℝ) * ν j.1)
  have hw (j : ι × ℕ) : 0 ≤ w j := div_nonneg (Depth.mass_nonneg (anti j.1) j.2)
    (mul_pos hr (hl.trans_le (low j.1))).le
  have pay (j : ι × ℕ) :
      (r : ℝ) * ν j.1 * w j = Depth.mass (f j.1) j.2 :=
    mul_div_cancel₀ _ (mul_pos hr (hl.trans_le (low j.1))).ne'
  refine ⟨r,w,NNReal.coe_pos.mp hr,hw,?_,pay⟩
  intro s
  apply lt_of_mul_lt_mul_left _ (mul_pos hr hl).le
  rw [mul_sum]
  refine lt_of_le_of_lt (le_trans (sum_le_sum fun j _ => ?_)
    (prime_mass_bound zero mono anti bd s)) ?_
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (low j.1) hr.le) (hw j)).trans
      ((pay j).trans_le (le_mul_of_one_le_left (Depth.mass_nonneg (anti j.1) j.2)
        (le_add_of_nonneg_left (Nat.cast_nonneg _))))
  have bound := (div_lt_iff₀ (mul_pos pos hl)).mp cap
  linarith only [bound]

end JetGeometry
