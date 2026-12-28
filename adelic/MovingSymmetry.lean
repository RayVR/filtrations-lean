import MovingProduct
import CommonTotal
import ConjugatePairing

/-!
# Negligible common mass implies equality on every pair

After normalization, a sublinear common log divisor
cannot affect either regular coordinate. Keep both
singular coordinates unchanged.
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

include ha hd hm large in
theorem moving_regular (small : miss) (y x : X) :
    (Q).pair (f (boundedPart y)) (f (boundedPart x)) =
      (Q).pair (boundedPart y) (boundedPart x) := by
  let maps := fun k => splitScale h (n k : F) (ht k)
  refine truncated_to_regular Q f id (actions_embedding X maps).isometry.continuous continuous_id y x ?_
  intro B R
  obtain ⟨E,bound⟩ := common_total ha hd h
  have hy := y.represents_out.truncate B
  have hx := x.represents_out.truncate R
  have pos := large.eventually (eventually_gt_atTop 0)
  have first := moving_pair_limit X m (actions_represent maps hy) (actions_represent maps hx) pos
  have second := moving_pair_limit X m hy hx pos
  have error := ((large.const_div_atTop E).add small).const_mul ((16 + 2 * (R:ℝ)) * B)
  rw [add_zero,mul_zero] at error
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  refine le_antisymm (le_of_tendsto_of_tendsto (first.sub second).abs error ?_) (abs_nonneg _)
  filter_upwards [large.eventually (eventually_gt_atTop 0)] with k hk
  rw [← sub_div,abs_div,abs_of_pos hk,← add_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (bound _ (hn k) _ (hm k) _ _ B R) hk.le

include ha hd hm large in
theorem moving_symmetry (small : miss) (y x : X) :
    (Q).pair (e y) (e x) = (Q).pair y x := by
  have pos := large.eventually (eventually_gt_atTop 0)
  rw [moving_product X m pos,moving_product X m pos y x,
    (regular_coordinates T (conjugate_regular X h σ t ht) y).1,
    (regular_coordinates T (conjugate_regular X h σ t ht) x).1,
    (regular_coordinates T (conjugate_regular X h σ t ht) y).2,
    (regular_coordinates T (conjugate_regular X h σ t ht) x).2]
  congr 1
  change (Q).pair ((ρ).symm (f (ρ (boundedPart y)))) ((ρ).symm (f (ρ (boundedPart x)))) =
    (Q).pair (boundedPart y) (boundedPart x)
  rw [← moving_relabel X m σ ((ρ).symm _) ((ρ).symm _),Equiv.apply_symm_apply,
    Equiv.apply_symm_apply,← relabel_regular,← relabel_regular,
    moving_regular ha hd h n hn m hm large small,
    relabel_regular,relabel_regular,moving_relabel]

end JetGeometry
