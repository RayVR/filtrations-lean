import DiscDegrees
import VaryingCoordinates

/-!
# The degrees in a fixed chart tend to zero under repeated dilation

Fix a filtration before taking the ultralimit. A scale c of
absolute value less than one gives pairwise distinct discs
when the same chart is composed with the dilations c^m.
The corresponding reduced degrees form a summable sequence.
-/
open NumberField IsDedekindDomain Filter Topology ParabolicBundle
open LimitBundleFiltration FiltrationCone CatZeroCone CatZeroCone.Ultralimit
open IsDedekindDomain.HeightOneSpectrum
open scoped NNReal

open RankModule ValuedModule MetricLattice RealFiltration BundleFiltration MetricLatticeHom
namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] (𝔭 : HeightOneSpectrum (𝓞 F))

local notation "ν" => 𝔭.valuation F
local notation "σ₀" => 𝔭.toResidue
local notation "incl" => algebraMap (𝓞 F) F

variable {M : RankModule F} {N : RankModule 𝔽̄_[𝔭.p]}
  (r : M.Reduction 𝔭.toResidue N) (a b : F) (nb : b ≠ 0) {ξ : BundleFiltration M}

/-- The finite-stage analogue of the summability estimate along one orbit of discs. -/
theorem dilation_limit (c : F) (nz : c ≠ 0) (small : ν c < 1)
    (h : ξ.HasFiniteDegreeSteps) :
    Tendsto (fun m : ℕ => BundleFiltration.quotientDegree
      (((ξ.map (Subbundle.pullback (scaleLine _ (pow_ne_zero m nz)))).map
        (Subbundle.pullback (affineLine a b nb))).map r.subbundleHom)) atTop (𝓝 0) := by
  let A (m : ℕ) := c^m * a
  let B (m : ℕ) := c^m * b
  have units (m) : B m ≠ 0 := mul_ne_zero (pow_ne_zero m nz) nb
  let f (m) := affineLine (A m) (B m) (units m)
  let d (m) := BundleFiltration.quotientDegree ((ξ.map (Subbundle.pullback (f m))).map r.subbundleHom)
  have inj : Function.Injective (fun m => ν (B m)) := by
    intro i j eq
    simp only [B,map_mul,map_pow] at eq
    have anti := pow_right_strictAnti₀ ((ν).pos_iff.mpr nz) small
    exact anti.injective (mul_right_cancel₀ ((ν).ne_zero_iff.mpr nb) eq)
  have lim : Tendsto d atTop (𝓝 0) := by
    apply Summable.tendsto_atTop_zero
    refine summable_of_sum_le (c := ξ.quotientDegree) (fun _ => quotientDegree_nonneg _) ?_
    intro s
    rw [← Finset.sum_coe_sort]
    exact filtered_discs 𝔭 r (fun m : s => A m) (fun m : s => B m) (fun m => units m)
      (fun i j ne eq => (ne (Subtype.ext (inj eq).symm)).elim) h
  refine lim.congr' (Eventually.of_forall fun m => ?_)
  have comp : ∀ᶠ s in cofinite, f m s = scaleLine _ (pow_ne_zero m nz) (affineLine a b nb s) := by
    filter_upwards [eventually_cofinite_ne OnePoint.infty] with s ne
    cases s with
    | infty => exact (ne rfl).elim
    | coe t => simp [f,A,B,mul_add,mul_assoc]
  have eq : ξ.map (Subbundle.pullback (f m)) =
      (ξ.map (Subbundle.pullback (scaleLine _ (pow_ne_zero m nz)))).map
        (Subbundle.pullback (affineLine a b nb)) :=
    RealFiltration.ext fun t => pullback_comp _ _ _ comp (h.stepsIn t)
  unfold d
  rw [eq]

/-- One scale can shrink all the primes in a finite list. -/
theorem simultaneous_scale {ι : Type} (P : ι → HeightOneSpectrum (𝓞 F)) (s : Finset ι) :
    ∃ c : F, c ≠ 0 ∧ ∀ i ∈ s, (P i).valuation F c < 1 := by
  classical
  have hit (i) := (Submodule.ne_bot_iff _).mp (P i).ne_bot
  choose x hx nx using hit
  refine ⟨incl (∏ i ∈ s, x i),?_,?_⟩
  · exact RingOfIntegers.coe_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => nx i)
  intro i hi
  apply ((P i).valuation_lt_one_iff_mem (K := F) _).mpr
  rw [← Finset.prod_erase_mul s x hi]
  exact (P i).asIdeal.mul_mem_left _ (hx i)

end JetGeometry
