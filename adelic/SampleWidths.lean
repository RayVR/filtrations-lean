import Depth
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Widths for a prescribed sequence

The drops of the successive increments give the widths.
One common scale factor fits the entire distribution into
any positive interval.
-/

noncomputable section
open Filter Topology Finset
open scoped fwdDiff NNReal

namespace JetGeometry

theorem sample_widths {f : ℕ → ℝ} (zero : f 0 = 0) (mono : Monotone f)
    (anti : Antitone (Δ_[1] f)) (lim : Tendsto (Δ_[1] f) atTop (𝓝 0))
    {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) :
    ∃ (r : ℝ≥0) (w : ℕ → ℝ), 0 < r ∧ (∀ i, 0 ≤ w i) ∧
      (∀ n, ∑ i ∈ range n, w i < ε) ∧
      ∀ n : ℕ, Tendsto (fun k => (r:ℝ) *
        ∑ i ∈ range k, (↑(min (n:ℝ≥0) ((i+1:ℕ):ℝ≥0)) : ℝ) * c * w i) atTop (𝓝 (f n)) := by
  have last : Depth.residual f = 0 := tendsto_nhds_unique (Depth.limit mono anti) lim
  obtain ⟨r,large⟩ := exists_gt (max 0 (Δ_[1] f 0 / (ε*c)))
  obtain ⟨pos,fit⟩ := max_lt_iff.mp large
  lift r to ℝ≥0 using pos.le
  let w := fun i => Depth.mass f i / ((r : ℝ)*c)
  have den := mul_pos pos hc
  refine ⟨r,w,NNReal.coe_pos.mp pos,fun i => div_nonneg (Depth.mass_nonneg anti i) den.le,?_,?_⟩
  · intro n
    have part : ∑ i ∈ range n, Depth.mass f i = Δ_[1] f 0 - Δ_[1] f n :=
      sum_range_sub' (Δ_[1] f) n
    unfold w
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv,part,div_lt_iff₀ den]
    have base := (div_lt_iff₀ (mul_pos he hc)).mp fit
    linarith only [base,Depth.slope_nonneg mono n]
  intro n
  have cl := Depth.clipped zero mono anti n
  rw [last,mul_zero,sub_zero] at cl
  refine cl.tendsto_sum_nat.congr fun k => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [min_comm (n : ℝ≥0),← Nat.cast_min,NNReal.coe_natCast]
  unfold w
  field_simp

end JetGeometry
