import MovingBound
import SplitDivisors
import SplitHeightExact

/-!
# Exact divisor measurements after the limit

Keep the order of the operations. First take the common
divisor at a stage, then pass to the limit. The test with
the original multiplier attains the height.
-/

noncomputable section
open Discrete Discrete.PartitionProfile NumberField IsDedekindDomain ValuedModule RankModule MetricLattice RealFiltration
  CatZeroCone CatZeroCone.Ultralimit FiltrationCone Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
variable {A C D : X.M.Sub Unit}
  (ha : IsDefinableFrom X.steps A) (hc : IsDefinableFrom X.steps C)
  (hd : IsDefinableFrom X.steps D)
  (h : IsCompl A D) (g : IsCompl A C)
  (n : ℕ → ℕ) (hn : ∀ k, 0 < n k)
local notation "f" => (splitEquiv h (fun k => (n k : F))
  (fun k => Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hn k))))
local notation "z₀" => (ofConst (hyperfilter ℕ) (indicator C) : X)
local notation "d₀" => (ofConst (hyperfilter ℕ) (indicator D) : X)
local notation "r" => (dim C - dim (C ⊓ D))

include ha hc hd h g in
theorem divisor_profile (m : ℕ → ℕ) (hm : ∀ k, 0 < m k)
    (s : ℕ → ℝ) (large : Tendsto s (hyperfilter ℕ) atTop)
    {b : ℝ} (rate : Tendsto (fun k => Real.log (m k) / s k) (hyperfilter ℕ) (𝓝 b)) :
    Tendsto (fun k => Real.log ((m k).gcd (n k)) / s k * r) (hyperfilter ℕ)
      (𝓝 (b * (movingDivisor X m).excess (f z₀) d₀)) := by
  obtain ⟨E,price⟩ := split_divisor_error ha hc hd h g
  have rep := splitEquiv_indicator h (fun k => (n k : F))
    (fun k => Nat.cast_ne_zero.mpr (hn k).ne') C
  have full := moving_limit X m s rep (Represents.const (indicator D)) rate
  have small := large.const_div_atTop E
  have lo := full.sub small
  have hi := full.add small
  rw [sub_zero] at lo
  rw [add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  all_goals
    filter_upwards [large.eventually (eventually_ge_atTop 0)] with k hk
    simp only [inner_indicator_indicator,div_mul_eq_mul_div,← sub_div,← add_div]
    apply div_le_div_of_nonneg_right _ hk
    have bound := abs_le.mp (price (n k) (hn k) (m k) (hm k))
    linarith only [bound.1,bound.2]

include ha hc hd h g in
theorem divisor_attains {a : ℝ}
    (rate : Tendsto (fun k => Real.log (n k) / k.factorial) (hyperfilter ℕ) (𝓝 a)) :
    a * (movingDivisor X n).excess (f z₀) d₀ = a * r := by
  refine tendsto_nhds_unique (divisor_profile ha hc hd h g n hn n hn
    (fun k => k.factorial) tendsto_factorial_hyperfilter rate)
    ((rate.mul_const r).congr fun k => ?_)
  rw [Nat.gcd_self]

include ha hc hd h g in
theorem profile_height {a : ℝ}
    (rate : Tendsto (fun k => Real.log (n k) / k.factorial) (hyperfilter ℕ) (𝓝 a)) (b : ℝ) :
    HeightLE (f z₀) b ↔ a * r ≤ b := by
  constructor
  · intro hy
    exact (divisor_attains ha hc hd h g n hn rate).symm.trans_le (moving_bound hd n rate hy)
  intro le Λ
  have cost := split_height_upper ha hc hd h n hn rate Λ
  simpa using cost.trans (show _ ≤ b from by simpa using le)

theorem splitEquiv_anchor : f d₀ = d₀ :=
  (splitEquiv_indicator h _ _ D).unique (Represents.const (indicator D))
    fun _ => congrArg indicator (splitScale_anchor h _)

end JetGeometry
