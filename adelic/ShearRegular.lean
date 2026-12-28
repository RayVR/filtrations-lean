import ShearUniform
import MovingSymmetry

/-!
# All nontrivial divisor tests on regular weights

The denominator of a normalized test is at least log 2.
The uniform error bound therefore applies even to
bounded divisors. The two actions have equal pairings.
-/

noncomputable section
open Discrete Discrete.PartitionProfile NumberField IsDedekindDomain ValuedModule RankModule
  MetricLattice RealFiltration CatZeroCone CatZeroCone.Ultralimit FiltrationCone Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
variable {A C D : X.M.Sub Unit}
  (ha : IsDefinableFrom X.steps A) (hc : IsDefinableFrom X.steps C)
  (hd : IsDefinableFrom X.steps D)
  (h : IsCompl A D) (g : IsCompl A C)
  (a : ℕ → ℕ) (m : ℕ → ℕ)
local notation "U" => (hyperfilter ℕ)
local notation "t" => (fun k => (1 + (Nat.factorial k : F) * (a k : F)))
local notation "ht" => (fun k => factorial_shear_nonzero (F := F) k (a k))
local notation "f" => (splitEquiv h t ht)
local notation "j" => (splitEquiv g t ht)
local notation "Q" => (movingDivisor X m)

include ha hc hd h g in
theorem shear_regular (large : ∀ᶠ k in U, 2 ≤ m k) (y x : X) :
    (Q).pair (f (boundedPart y)) (f (boundedPart x)) =
      (Q).pair (j (boundedPart y)) (j (boundedPart x)) := by
  let left := fun k => splitScale h (t k) (ht k)
  let right := fun k => splitScale g (t k) (ht k)
  refine truncated_to_regular Q f j (actions_embedding X left).isometry.continuous
    (actions_embedding X right).isometry.continuous y x ?_
  intro B R
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have le : ∀ᶠ k in U, Real.log 2 ≤ Real.log (m k) :=
    large.mono fun _ l => Real.log_le_log (by norm_num) (by exact_mod_cast l)
  have pos := le.mono fun _ lk => log2.trans_le lk
  have hy := y.represents_out.truncate B
  have hx := x.represents_out.truncate R
  have one := moving_pair_limit X m (actions_represent left hy) (actions_represent left hx) pos
  have two := moving_pair_limit X m (actions_represent right hy) (actions_represent right hx) pos
  obtain ⟨d,lim,bound⟩ := shear_divisors ha hc hd h g
  have error : Tendsto (fun k => 2 * (B:ℝ) * (8 * d k) / Real.log 2) U (𝓝 0) := by
    simpa only [mul_zero,zero_div] using
      (((lim.mono_left Nat.hyperfilter_le_atTop).const_mul 8).const_mul (2 * (B:ℝ))).div_const
        (Real.log 2)
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  refine le_antisymm (le_of_tendsto_of_tendsto (one.sub two).abs error ?_) (abs_nonneg _)
  filter_upwards [le] with k hk
  rw [← sub_div,abs_div,abs_of_pos (log2.trans_le hk)]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) log2 hk).trans
    (div_le_div_of_nonneg_right (bound k (a k) (m k) (x.out k) (y.out k) B R) log2.le)

end JetGeometry
