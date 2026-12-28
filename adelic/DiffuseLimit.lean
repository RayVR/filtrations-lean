import BlockScale
import DiffuseStage

/-!
# Simultaneous avoidance in the limit

The number of prescribed tests increases with the stage.
The construction also bounds the mass at every prime power,
including primes that depend on the selected multiplier.
-/

noncomputable section
open Filter Topology Finset
namespace JetGeometry

local notation "j(" k ")" => (Nat.sqrt (Nat.sqrt k))
local notation "d(" k ")" => (j(k)*j(k) : ℕ)
local notation "H(" k ")" => ((Nat.factorial k : ℝ))
local notation "B(" k ")" => (Real.log 3 + 2 * Real.log H(k))
local notation "U" => (hyperfilter ℕ)

variable (M : ℕ → ℕ → ℕ) (hm : ∀ i k, 0 < M i k)
  (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
  (thin : Tendsto (fun k => a k / (d(k):ℝ)) U (𝓝 0))

include hm ha thin in
theorem diffuse_limit :
    ∃ n : ℕ → ℕ, (∀ k, 0 < n k) ∧
      (∀ k, ∃ q : ℕ, n k = 1 + k.factorial * q) ∧
      (∀ᶠ k in U, a k * H(k) ≤ Real.log (n k)) ∧
      Tendsto (fun k => Real.log (n k) / H(k) - a k) U (𝓝 0) ∧
      (∀ i, Tendsto (fun k => Real.log (Nat.gcd (M i k) (n k)) / Real.log (M i k)) U (𝓝 0)) ∧
      (∀ p b : ℕ → ℕ, (∀ k, (p k).Prime) →
        Tendsto (fun k => Real.log (Nat.gcd (p k ^ b k) (n k)) / H(k)) U (𝓝 0)) := by
  have stages (k : ℕ) :
      ∃ n : ℕ, 0 < n ∧ (∃ q : ℕ, n = 1 + k.factorial * q) ∧
      (0 < j(k) → a k * H(k) ≤ Real.log n ∧
        Real.log n ≤ a k * H(k) + (d(k):ℝ) * B(k) ∧
        (∀ p : ℕ, p.Prime → ∀ e : ℕ, Real.log (Nat.gcd (p^e) n) ≤
          a k * H(k) / (d(k):ℝ) + B(k)) ∧
        ∀ l < j(k), Real.log ((M l k).gcd n) / Real.log (M l k) ≤ 1 / j(k)) := by
    by_cases pos : 0 < j(k)
    · obtain ⟨n,np,cong,h⟩ := diffuse_stage pos (blocks_fit k) (fun i => M i k)
        (fun i => hm i k) (mul_nonneg (ha k) (show 0 ≤ H(k) by positivity))
      exact ⟨n,np,cong,fun _ => h⟩
    exact ⟨1,Nat.one_pos,⟨0,by simp⟩,fun h => (pos h).elim⟩
  choose n np cong good using stages
  have big := block_count_large.eventually (eventually_gt_atTop 0)
  refine ⟨n,np,cong,big.mono (fun k hk => (good k hk).1),?_,?_,?_⟩
  · refine squeeze_zero' ?_ ?_ block_error
    · filter_upwards [big] with k hk
      exact sub_nonneg.mpr ((le_div_iff₀ (by positivity)).mpr (good k hk).1)
    filter_upwards [big] with k hk
    rw [sub_le_iff_le_add,add_comm,div_le_iff₀ (by positivity),add_mul,
      div_mul_cancel₀ _ (by positivity)]
    exact (good k hk).2.1
  · intro i
    refine squeeze_zero' (Eventually.of_forall fun k => overlap_nonneg (hm i k)) ?_
      (block_count_real.const_div_atTop 1)
    filter_upwards [big,block_count_large.eventually (eventually_gt_atTop i)] with k hk hi
    exact (good k hk).2.2.2 i hi
  intro p b hp
  have err := thin.add block_error
  rw [add_zero] at err
  refine squeeze_zero' ?_ ?_ err
  · filter_upwards with k
    have pos := Nat.gcd_pos_of_pos_left (n k) (pow_pos (hp k).pos (b k))
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast pos)) (by positivity)
  filter_upwards [big] with k hk
  have dp : (1:ℝ) ≤ (d(k):ℝ) := by exact_mod_cast Nat.mul_pos hk hk
  have b0 : 0 ≤ B(k) := add_nonneg (Real.log_nonneg (by norm_num))
    (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast Nat.factorial_pos k)))
  rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity),
    div_mul_eq_mul_div]
  exact ((good k hk).2.2.1 (p k) (hp k) (b k)).trans
    (add_le_add le_rfl (le_mul_of_one_le_left b0 dp))

end JetGeometry
