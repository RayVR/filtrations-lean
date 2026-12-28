import CoprimeChoices

/-!
# The cost of the common congruences vanishes

The side length of the square is at most the square root
of k!. The cost per entry is logarithmic in k!.
-/

noncomputable section
open Filter Topology Finset
namespace JetGeometry

local notation "j(" k ")" => (Nat.sqrt (Nat.sqrt k))
local notation "d(" k ")" => (j(k)*j(k) : ℕ)
local notation "H(" k ")" => ((Nat.factorial k : ℝ))
local notation "B(" k ")" => (Real.log 3 + 2 * Real.log H(k))
local notation "U" => (hyperfilter ℕ)

theorem block_count_large : Tendsto (fun k => j(k)) U atTop := by
  refine tendsto_atTop.mpr fun n => Nat.hyperfilter_le_atTop ?_
  filter_upwards [eventually_ge_atTop (n*n*(n*n))] with k hk
  exact Nat.le_sqrt.mpr (Nat.le_sqrt.mpr hk)

theorem block_count_real : Tendsto (fun k => (j(k):ℝ)) U atTop :=
  tendsto_natCast_atTop_atTop.comp block_count_large

theorem blocks_fit (k : ℕ) : d(k)*d(k) ≤ k := by
  have hj : d(k) ≤ Nat.sqrt k := Nat.sqrt_le _
  exact (Nat.mul_le_mul hj hj).trans (Nat.sqrt_le k)

theorem block_error :
    Tendsto (fun k => (d(k):ℝ) * B(k) / H(k)) U (𝓝 0) := by
  have large := Real.tendsto_sqrt_atTop.comp tendsto_factorial_hyperfilter
  have tail := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp large).const_mul (4:ℝ)
  have lim := (large.const_div_atTop (Real.log 3)).add tail
  rw [mul_zero,add_zero] at lim
  refine squeeze_zero (fun k => ?_) (fun k => ?_) lim
  all_goals
    have b : 0 ≤ B(k) := add_nonneg (Real.log_nonneg (by norm_num))
      (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast Nat.factorial_pos k)))
  · positivity
  have ub : (d(k):ℝ) ≤ √H(k) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq,← Nat.cast_mul]
    exact_mod_cast (blocks_fit k).trans (Nat.self_le_factorial k)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ub b)
    (by positivity : 0 ≤ H(k))).trans ?_
  change √H(k) * B(k) / H(k) ≤ Real.log 3 / √H(k) + 4 * (Real.log √H(k) / √H(k))
  rw [Real.log_sqrt (by positivity)]
  have root := Real.sq_sqrt (show 0 ≤ H(k) by positivity)
  have nz : 0 < √H(k) := by positivity
  field_simp
  nlinarith only [congrArg (· * B(k)) root]

end JetGeometry
