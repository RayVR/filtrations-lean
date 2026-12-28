import MetricLevels
import PowerHeights

/-!
# One sequence of finite levels for every point

For any fixed nonzero integral tuple the principal norm
of the power sum grows at most exponentially. Level m^m
therefore suffices eventually. The threshold can depend
on the tuple.
-/

noncomputable section
open Filter Topology Module NumberField Function Set
namespace HeightGeometry.Coordinates
variable {L : Type} [Field L] [NumberField L]
local notation "Sub" R:max => AddSubgroup (R × R × R)
variable {U V : Type*} [Dist U] [Dist V]
open Powers

theorem depth_large : Tendsto (fun m : ℕ => m ^ m) atTop atTop := by
  refine tendsto_atTop_mono ?_ tendsto_id
  intro m
  by_cases h : m = 0
  · simp [h]
  exact Nat.le_self_pow h m

theorem growth {a : ℕ → ℕ} {b : ℝ} (h : Tendsto
    (fun m : ℕ => Real.log (a m) / m) atTop (𝓝 b)) :
    ∀ᶠ m : ℕ in atTop, a m ≤ m ^ m := by
  have large : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (gt_mem_nhds (show b < b+1 by linarith)),
    large.eventually (eventually_ge_atTop (b+1)),eventually_gt_atTop 0] with m lo hi pos
  by_cases z : a m = 0
  · simp [z]
  have p : (0:ℝ) < m := Nat.cast_pos.mpr pos
  have q : (0:ℝ) < a m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)
  have u : Real.log (a m) / m ≤ Real.log m := (le_of_lt lo).trans hi
  have v := (div_le_iff₀ p).mp u
  rw [mul_comm,← Real.log_pow,← Nat.cast_pow] at v
  exact Nat.cast_le (α := ℝ) |>.mp ((Real.log_le_log_iff q (by positivity)).mp v)

theorem Measures.at_level {C : ∀ n, Level L n → U} (h : Measures C)
    {I : Ideal (𝓞 L)} (hi : I ≠ ⊥) {n : ℕ} (le : Ideal.absNorm I ≤ n) :
    3 * Marks.reading (C n ⊤) (C n (values (I.map (reduce L n)))) =
      Real.log (Ideal.absNorm I) / (finrank ℚ L : ℝ) := by
  rw [h.2,pull_values _ (reduce_surjective n),sup_eq_left.mpr (kernel_le hi le),
    index_values,Ideal.absNorm_eq_index]

theorem Measures.powers {C : ∀ n, Level L n → U} (h : Measures C)
    {ι : Type} [Fintype ι] {x : ι → 𝓞 L} (hx : x ≠ 0) :
    ∀ᶠ m : ℕ in atTop, 3 * Marks.reading (C (m^m) ⊤)
      (C (m^m) (values (Ideal.span {probe (reduce L (m^m) ∘ x) m}))) =
      Real.log (Ideal.absNorm (Ideal.span {probe x m})) / (finrank ℚ L : ℝ) := by
  filter_upwards [eventual_ne x hx,growth (arch_rate x hx)] with m ne le
  simpa only [Ideal.map_span,Set.image_singleton,probe_map] using
    h.at_level (mt Ideal.span_singleton_eq_bot.mp ne) le

end HeightGeometry.Coordinates
