import DivisorProfile
import MovingSymmetry
import FixedWeights
import HeightProjection

/-!
# An exact criterion for a moving pairing to be invariant

For any divisor of divergent norm, test the common
logarithmic mass against the multiplier. If a positive
fraction survives, a single pair detects the change.
If no fraction survives, the whole pairing is invariant.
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
  (m : ℕ → ℕ) (hm : ∀ k, 0 < m k)
  (large : Tendsto (fun k => Real.log (m k)) (hyperfilter ℕ) atTop)
local notation "t" => (fun k => (n k : F))
local notation "ht" => (fun k => (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hn k)) : (n k : F) ≠ 0))
local notation "f" => (splitEquiv h t ht)
local notation "Q" => (movingDivisor X m)
local notation "miss" => (Tendsto (fun k => Real.log (Nat.gcd (m k) (n k)) / Real.log (m k))
  (hyperfilter ℕ) (𝓝 0))
variable (σ : ℕ → LocalPerm)
local notation "ρ" => (relabelEquiv X σ)
local notation "T" => (Equiv.trans ρ (Equiv.trans f (Equiv.symm ρ)))
local notation "e" => (regularAction T (conjugate_regular X h σ t ht))
local notation "z₀" => (ofConst (hyperfilter ℕ) (indicator C) : X)
local notation "d₀" => (ofConst (hyperfilter ℕ) (indicator D) : X)
local notation "r" => (dim C - dim (C ⊓ D))
local notation "u" => (Equiv.symm ρ z₀)
local notation "w" => (Equiv.symm ρ d₀)

include large in
theorem log_self_rate :
    Tendsto (fun k => Real.log (m k) / Real.log (m k)) (hyperfilter ℕ) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [large.eventually (eventually_gt_atTop 0)] with k hk
  exact (div_self hk.ne').symm

include hc hd large in
theorem constant_divisor_zero : (Q).excess z₀ d₀ = 0 := by
  obtain ⟨E,pay⟩ := divisor_ceiling hd
  have lim := moving_limit X m (fun k => Real.log (m k))
    (Represents.const (indicator C)) (Represents.const (indicator D)) (log_self_rate m large)
  rw [one_mul] at lim
  refine le_antisymm (le_of_tendsto_of_tendsto lim
    (large.const_div_atTop (E - X.boxDeg 0 C)) ?_) (sub_nonneg.mpr ((Q).inner_le _ _))
  filter_upwards [large.eventually (eventually_ge_atTop 0)] with k hk
  rw [inner_indicator_indicator]
  apply div_le_div_of_nonneg_right _ hk
  linarith only [pay (m k) C hc]

include hc in
theorem conjugate_indicator : e u = (ρ).symm (f z₀) := by
  have low := (relabel_inverse_height X σ z₀ 0).mpr (indicator_zero_height hc)
  rw [regular_value _ _ (height_fixed low)]
  change (ρ).symm (f (ρ u)) = _
  rw [Equiv.apply_symm_apply]

include hd in
theorem fixed_anchor : e w = w := by
  rw [conjugate_indicator hd h n hn σ,splitEquiv_anchor h n hn]

include ha hc hd h g hm large in
theorem relative_profile :
    Tendsto (fun k => Real.log (Nat.gcd (m k) (n k)) / Real.log (m k) * r)
      (hyperfilter ℕ) (𝓝 ((Q).pair (e u) (e w) - (Q).pair u w)) := by
  have lim := divisor_profile ha hc hd h g n hn m hm (fun k => Real.log (m k)) large
    (log_self_rate m large)
  rw [one_mul] at lim
  have base := constant_divisor_zero hc hd m large
  have emb : IsConeEmbedding f := actions_embedding X (fun k => splitScale h _ (ht k))
  have inner := emb.map_inner z₀ d₀
  rw [splitEquiv_anchor h n hn] at inner
  rw [conjugate_indicator hc h n hn σ,fixed_anchor hd h n hn σ,← moving_relabel X m σ ((ρ).symm _) w,
    ← moving_relabel X m σ u w,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  unfold BusemannPairing.excess at base lim
  rw [inner,← sub_eq_zero.mp base] at lim
  exact lim

include ha hc hd h g hm large in
theorem moving_symmetry_iff (diff : C ≠ D) :
    (∀ y x : X, (Q).pair (e y) (e x) = (Q).pair y x) ↔ miss := by
  refine ⟨fun same => ?_,fun small => moving_symmetry ha hd h n hn m hm large σ small⟩
  have lim := relative_profile ha hc hd h g n hn m hm large σ
  rw [same,sub_self] at lim
  have div := lim.div_const r
  simpa only [zero_div,mul_div_cancel_right₀ _ (interval_width h g diff).ne'] using div

end JetGeometry
