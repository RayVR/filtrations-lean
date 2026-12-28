import PowerSumBounds

/-!
# The logarithmic growth rate at a complex embedding
-/

noncomputable section
open Filter Topology Function Real

namespace HeightGeometry.Powers
variable {ι : Type} [Fintype ι]
variable [Nonempty ι]

theorem rate {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun n : ℕ => log (c * a^n) / n) atTop (𝓝 (log a)) := by
  have z := (tendsto_const_nhds (x := log c)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have lim := z.add (tendsto_const_nhds (x := log a))
  rw [zero_add] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n pos
  rw [log_mul hc.ne' (pow_ne_zero _ ha.ne'),log_pow,add_div,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr pos.ne')]

theorem complex_rate (x : ι → ℂ) (pos : 0 < ⨆ i, ‖x i‖) :
    (∀ᶠ n : ℕ in atTop, probe x n ≠ 0) ∧
    Tendsto (fun n : ℕ => log ‖probe x n‖ / n) atTop (𝓝 (log (⨆ i, ‖x i‖))) := by
  obtain ⟨c,hc,bounds⟩ := norm_bounds x pos
  have nz : ∀ᶠ n : ℕ in atTop, 0 < ‖probe x n‖ :=
    bounds.mono fun n e => (mul_pos hc (pow_pos pos n)).trans_le e.1
  refine ⟨nz.mono (fun _ h => norm_pos_iff.mp h),?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (rate pos hc)
    (rate pos (show 0 < 3*c by positivity))
  · filter_upwards [bounds] with n b
    exact div_le_div_of_nonneg_right (Real.log_le_log (mul_pos hc (pow_pos pos n)) b.1)
      (Nat.cast_nonneg _)
  filter_upwards [bounds,nz] with n b p
  exact div_le_div_of_nonneg_right (Real.log_le_log p b.2) (Nat.cast_nonneg _)

end HeightGeometry.Powers
