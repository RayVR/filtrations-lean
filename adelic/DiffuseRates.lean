import DiffuseLimit

/-!
# Finite and infinite rates with two avoidance properties

A constant target gives any prescribed finite height rate.
A target equal to the number of prescribed tests tends to
infinity, but its cost per factor still tends to zero.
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

include hm in
theorem diffuse_finite {a : ℝ} (ha : 0 ≤ a) :
    ∃ n : ℕ → ℕ, (∀ k, 0 < n k) ∧ (∀ k, ∃ q : ℕ, n k = 1 + k.factorial * q) ∧
      (∀ i, Tendsto (fun k => Real.log (Nat.gcd (M i k) (n k)) / Real.log (M i k)) U (𝓝 0)) ∧
      (∀ p b : ℕ → ℕ, (∀ k, (p k).Prime) →
        Tendsto (fun k => Real.log (Nat.gcd (p k ^ b k) (n k)) / H(k)) U (𝓝 0)) ∧
      Tendsto (fun k => Real.log (n k) / H(k)) U (𝓝 a) := by
  have large : Tendsto (fun k => (d(k):ℝ)) U atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono ?_ block_count_large)
    intro k
    exact Nat.le_mul_self _
  obtain ⟨n,pos,cong,_,lim,miss,prime⟩ :=
    diffuse_limit M hm (fun _ => a) (fun _ => ha) (large.const_div_atTop a)
  exact ⟨n,pos,cong,miss,prime,by simpa using lim.add_const a⟩

include hm in
theorem diffuse_infinite :
    ∃ n : ℕ → ℕ, (∀ k, 0 < n k) ∧ (∀ k, ∃ q : ℕ, n k = 1 + k.factorial * q) ∧
      (∀ i, Tendsto (fun k => Real.log (Nat.gcd (M i k) (n k)) / Real.log (M i k)) U (𝓝 0)) ∧
      (∀ p b : ℕ → ℕ, (∀ k, (p k).Prime) →
        Tendsto (fun k => Real.log (Nat.gcd (p k ^ b k) (n k)) / H(k)) U (𝓝 0)) ∧
      Tendsto (fun k => Real.log (n k) / H(k)) U atTop := by
  have thin : Tendsto (fun k => (j(k):ℝ) / (d(k):ℝ)) U (𝓝 0) := by
    refine (block_count_real.const_div_atTop 1).congr' ?_
    filter_upwards [block_count_real.eventually (eventually_gt_atTop 0)] with k hk
    rw [Nat.cast_mul]
    field_simp
  obtain ⟨n,pos,cong,low,_,miss,prime⟩ :=
    diffuse_limit M hm (fun k => j(k)) (fun _ => by positivity) thin
  refine ⟨n,pos,cong,miss,prime,tendsto_atTop_mono' _ ?_ block_count_real⟩
  filter_upwards [low] with k hk
  exact (le_div_iff₀ (by positivity)).mpr hk

theorem comparable_probe (m : ℕ → ℕ)
    (comparable : ∃ b : ℝ, 0 < b ∧ ∀ᶠ k in U, b * H(k) ≤ Real.log (m k)) :
    Tendsto (fun k => Real.log (m k)) U atTop ∧
    ∀ n : ℕ → ℕ, (∀ k, 0 < m k) →
      Tendsto (fun k => Real.log (Nat.gcd (m k) (n k)) / H(k)) U (𝓝 0) →
      Tendsto (fun k => Real.log (Nat.gcd (m k) (n k)) / Real.log (m k)) U (𝓝 0) := by
  obtain ⟨b,bp,low⟩ := comparable
  refine ⟨tendsto_atTop_mono' _ low (tendsto_factorial_hyperfilter.const_mul_atTop bp),?_⟩
  intro n pos small
  have lim := small.div_const b
  rw [zero_div] at lim
  refine squeeze_zero' (.of_forall fun k => overlap_nonneg (pos k)) ?_ lim
  filter_upwards [low] with k hk
  rw [div_div,mul_comm _ b]
  exact div_le_div_of_nonneg_left (Real.log_nonneg (by
    exact_mod_cast Nat.gcd_pos_of_pos_left (n k) (pos k))) (by positivity) hk

end JetGeometry
