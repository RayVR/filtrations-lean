import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplicities of an increasing concave sequence

The drop in each successive increment gives the mass at that depth.
The limiting increment gives an additional mass at infinity.
-/

noncomputable section
open Finset Filter Topology
open scoped fwdDiff

namespace Depth

variable (f : ℕ → ℝ)

/-- The amount lost at depth k + 1. -/
def mass (k : ℕ) : ℝ := Δ_[1] f k - Δ_[1] f (k + 1)

/-- The amount that survives at every depth. -/
def residual : ℝ := ⨅ k, Δ_[1] f k

variable {f} (zero : f 0 = 0) (pos : Monotone f) (anti : Antitone (Δ_[1] f))

include pos in
theorem slope_nonneg (n : ℕ) : 0 ≤ Δ_[1] f n := sub_nonneg.mpr (pos (Nat.le_succ _))

include anti in
theorem mass_nonneg (n : ℕ) : 0 ≤ mass f n := sub_nonneg.mpr (anti (Nat.le_succ _))

include pos in
theorem residual_nonneg : 0 ≤ residual f := le_ciInf (slope_nonneg pos)

include pos anti in
theorem limit : Tendsto (Δ_[1] f) atTop (𝓝 (residual f)) :=
  tendsto_atTop_ciInf anti ⟨0, Set.forall_mem_range.mpr (slope_nonneg pos)⟩

include zero in
theorem increments (m : ℕ) : ∑ i ∈ range m, Δ_[1] f i = f m := by
  simp only [fwdDiff, sum_range_sub, zero, sub_zero]

include zero pos anti in
theorem average : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 (residual f)) := by
  simpa only [div_eq_inv_mul, increments zero] using (limit pos anti).cesaro

include pos anti in
theorem tail (k : ℕ) :
    HasSum (fun i => mass f (k + i)) (Δ_[1] f k - residual f) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => mass_nonneg anti _)]
  have tr : Tendsto (fun i : ℕ => k + i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_left i k) tendsto_id
  refine ((tendsto_const_nhds (x := Δ_[1] f k)).sub ((limit pos anti).comp tr)).congr
    fun n => ?_
  simpa only [mass, Function.comp_def, Nat.add_assoc, Nat.add_zero] using
    (sum_range_sub' (fun i => Δ_[1] f (k + i)) n).symm

include zero in
theorem partial_moment (n : ℕ) :
    ∑ i ∈ range n, ((i : ℝ) + 1) * mass f i = f n - n * Δ_[1] f n := by
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    rw [sum_range_succ, ih, mass, Nat.cast_succ]
    unfold fwdDiff
    ring

include zero pos anti in
/-- The value at m counts at most m layers of each finite mass
and exactly m layers of the residual mass. -/
theorem clipped (m : ℕ) :
    HasSum (fun i : ℕ => (↑(min (i + 1) m) : ℝ) * mass f i)
      (f m - m * residual f) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg
    (fun _ => mul_nonneg (Nat.cast_nonneg _) (mass_nonneg anti _))]
  have lim := (tendsto_const_nhds (x := f m)).sub ((limit pos anti).const_mul (m : ℝ))
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [sum_range_add]
  have first : ∑ i ∈ range m, (↑(min (i + 1) m) : ℝ) * mass f i =
      f m - m * Δ_[1] f m := by
    refine (sum_congr rfl ?_).trans (partial_moment zero m)
    intro i hi
    rw [min_eq_left (mem_range.mp hi), Nat.cast_add, Nat.cast_one]
  have last : ∑ i ∈ range k, (↑(min (m + i + 1) m) : ℝ) * mass f (m + i) =
      m * (Δ_[1] f m - Δ_[1] f (m + k)) := by
    have h : ∑ i ∈ range k, mass f (m + i) = Δ_[1] f m - Δ_[1] f (m + k) := by
      simpa only [mass, Nat.add_assoc, Nat.add_zero] using
        sum_range_sub' (fun i => Δ_[1] f (m + i)) k
    rw [← h, mul_sum]
    exact sum_congr rfl fun i _ => by rw [min_eq_right (by omega : m ≤ m + i + 1)]
  rw [first,last]
  ring

include zero pos in
theorem residual_zero (bd : BddAbove (Set.range f)) : residual f = 0 := by
  have h : HasSum (Δ_[1] f) (⨆ n, f n) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (slope_nonneg pos)]
    simp_rw [increments zero]
    exact tendsto_atTop_ciSup pos bd
  exact le_antisymm (ge_of_tendsto' h.summable.tendsto_atTop_zero
    (fun i => ciInf_le ⟨0, Set.forall_mem_range.mpr (slope_nonneg pos)⟩ i)) (residual_nonneg pos)

include zero pos anti in
/-- A bounded profile has total first moment equal to its supremum. -/
theorem first_moment (bd : BddAbove (Set.range f)) :
    HasSum (fun i : ℕ => ((i : ℝ) + 1) * mass f i) (⨆ n, f n) := by
  let g (i : ℕ) := ((i : ℝ) + 1) * mass f i
  have hp (i : ℕ) : 0 ≤ g i := mul_nonneg (by positivity) (mass_nonneg anti _)
  have bound (n : ℕ) : ∑ i ∈ range n, g i ≤ ⨆ j, f j := by
    rw [show (∑ i ∈ range n, g i) = _ from partial_moment zero n]
    exact (sub_le_self _ (mul_nonneg (by positivity) (slope_nonneg pos _))).trans (le_ciSup bd n)
  have hs := summable_of_sum_range_le hp bound
  suffices he : ∑' i, g i = ⨆ j, f j from he ▸ hs.hasSum
  refine le_antisymm (le_of_tendsto' hs.hasSum.tendsto_sum_nat bound) (ciSup_le fun m => ?_)
  have h := clipped zero pos anti m
  rw [residual_zero zero pos bd, mul_zero, sub_zero] at h
  rw [← h.tsum_eq]
  refine h.summable.tsum_le_tsum (fun i => ?_) hs
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left (i + 1) m)
    (mass_nonneg anti _)

end Depth
