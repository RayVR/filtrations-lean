import PairingProduct
import MovingDivisor

/-!
# The product formula for a moving divisor

The normalized finite pairings have monotone increments
and the same response to shifts. These two laws pass
to the limit even when the prime support changes.
-/

noncomputable section
open Discrete Discrete.PartitionProfile NumberField IsDedekindDomain ValuedModule RankModule MetricLattice RealFiltration
  CatZeroCone CatZeroCone.Ultralimit FiltrationCone Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] (X : FiltrationCone F)
variable (m : ℕ → ℕ) (large : ∀ᶠ k in hyperfilter ℕ, 0 < Real.log (m k))
local notation "P" => (movingDivisor X m)

include large in
theorem moving_product (x y : X) :
    (P).pair x y = (P).pair (boundedPart x) (boundedPart y) +
      (P).pair (singularPart x) (singularPart y) := by
  apply pairing_product
  · intro x y le a b hab
    obtain ⟨u,v,hu,hv,order⟩ := exists_represents_le le
    obtain ⟨r,s,hr,hs,other⟩ := exists_represents_le hab
    refine le_of_tendsto_of_tendsto
      ((moving_pair_limit X m hr hv large).sub (moving_pair_limit X m hr hu large))
      ((moving_pair_limit X m hs hv large).sub (moving_pair_limit X m hs hu large)) ?_
    filter_upwards [large.mono (fun _ h => h.le)] with k hk
    rw [← sub_div,← sub_div]
    exact div_le_div_of_nonneg_right ((X.pairing (m k)).monotone_sub (order k) (other k)) hk
  · intro u v c
    refine tendsto_nhds_unique
      (moving_pair_limit X m (u.represents_out.shift c) v.represents_out large)
      (((moving_pair_limit X m u.represents_out v.represents_out large).add
        ((v.represents_out.tendsto_mean.const_mul 1).const_mul c)).congr' ?_)
    filter_upwards [large] with k hk
    rw [FiltrationPairing.shift_left,FiltrationPairing.pair_indicator_top]
    rw [show normalizedLogAbsNorm ((m k : 𝓞 F) : F) * (v.out k).mean =
      Real.log (m k) * (v.out k).mean by simp]
    field_simp
  intro u v c
  refine tendsto_nhds_unique
    (moving_pair_limit X m u.represents_out (v.represents_out.shift c) large)
    (((moving_pair_limit X m u.represents_out v.represents_out large).add
      ((u.represents_out.tendsto_mean.const_mul 1).const_mul c)).congr' ?_)
  filter_upwards [large] with k hk
  rw [FiltrationPairing.shift_right]
  rw [show normalizedLogAbsNorm ((m k : 𝓞 F) : F) * (u.out k).mean =
    Real.log (m k) * (u.out k).mean by simp]
  field_simp

end JetGeometry
