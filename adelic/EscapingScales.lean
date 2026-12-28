import DilationLimits
import Lib.ClassField.RayClass

/-!
# A common sequence of dilations for all finite primes

List the affine charts and the primes of a number field. In
term n choose a scale of absolute value less than one at the
first n primes. A sufficiently high power makes each of the
first n normalized degrees at most 1/(n+1).
-/
open NumberField IsDedekindDomain Filter Topology ParabolicBundle
open LimitBundleFiltration FiltrationCone CatZeroCone CatZeroCone.Ultralimit
open IsDedekindDomain.HeightOneSpectrum
open scoped NNReal

open BundleFiltration MetricLatticeHom
namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] (𝔭 : HeightOneSpectrum (𝓞 F))

local notation "ν" => 𝔭.valuation F
local notation "σ₀" => 𝔭.toResidue
local notation "incl" => algebraMap (𝓞 F) F

variable {A : FiltrationCone F} {Ω : LimitBundleFiltration A}

/-- For each fixed chart and prime the normalized quotient degree of the chosen
representatives tends to zero. This is an ordinary limit. -/
theorem escaping_scales (A : FiltrationCone F) (ξ : ℕ → BundleFiltration A.M)
    (h : ∀ n, (ξ n).HasFiniteDegreeSteps) :
    ∃ c : ℕ → Fˣ, ∀ (P : HeightOneSpectrum (𝓞 F)) (a b : F) (nb : b ≠ 0),
      Tendsto (fun n => BundleFiltration.quotientDegree
        ((((ξ n).map (Subbundle.pullback (scaleLine _ (c n).ne_zero))).map
          (Subbundle.pullback (affineLine a b nb))).map (A.reductionAt P).subbundleHom) /
            (WeightCone.scale (A.LimitFibre P) n : ℝ)) atTop (𝓝 0) := by
  have : Countable Fˣ := Units.val_injective.countable
  let I := HeightOneSpectrum (𝓞 F) × F × Fˣ
  obtain ⟨q,surj⟩ := exists_surjective_nat I
  let P (i : ℕ) := (q i).1
  let d (n : ℕ) (x : Fˣ) (y : I) := BundleFiltration.quotientDegree
    ((((ξ n).map (Subbundle.pullback (scaleLine _ x.ne_zero))).map
      (Subbundle.pullback (affineLine y.2.1 _ y.2.2.ne_zero))).map
        (A.reductionAt y.1).subbundleHom) / (WeightCone.scale (A.LimitFibre y.1) n : ℝ)
  have small (n : ℕ) : ∃ x : Fˣ, ∀ i ∈ Finset.range n, d n x (q i) ≤ 1/((n:ℝ)+1) := by
    obtain ⟨t,nt,lt⟩ := simultaneous_scale P (Finset.range n)
    let c (m : ℕ) := Units.mk0 (t^m) (pow_ne_zero m nt)
    have enough : ∀ᶠ m in atTop, ∀ i ∈ Finset.range n, d n (c m) (q i) ≤ 1/((n:ℝ)+1) := by
      apply (eventually_all_finset _).mpr
      intro i hi
      have step := dilation_limit (P i) (A.reductionAt (P i)) (q i).2.1 _ (q i).2.2.ne_zero
        t nt (lt i hi) (h n)
      have lim : Tendsto (fun m => d n (c m) (q i)) atTop (𝓝 0) := by
        simpa only [zero_div] using! step.div_const (WeightCone.scale (A.LimitFibre (P i)) n : ℝ)
      exact lim.eventually_le_const (by positivity)
    obtain ⟨m,hm⟩ := enough.exists
    exact ⟨c m,hm⟩
  choose c hc using small
  refine ⟨c,fun Q a b nb => ?_⟩
  let y : I := (Q,a,Units.mk0 b nb)
  obtain ⟨i,hi⟩ := surj y
  change Tendsto (fun n => d n (c n) y) atTop (𝓝 0)
  rw [← hi]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg (quotientDegree_nonneg _) (by positivity)
  exact (eventually_gt_atTop i).mono fun n hn => hc n i (Finset.mem_range.mpr hn)

end JetGeometry
