import MixturePair
import FrameMeasure

/-!
# Step ranks from the averaged reference tests

The limit uses closed half-lines. It remains valid if the
variance measure gives positive mass to zero.
-/

noncomputable section
open NumberField ValuedModule RankModule Filter Topology Set
  MeasureTheory ProbabilityTheory Discrete Discrete.PartitionProfile Gaussian
open scoped NNReal
namespace HeightGeometry.Scales
open Lines Mixture

variable {ρ : ProbabilityMeasure ℝ≥0}
  (small : ∀ᵐ v ∂(ρ : Measure ℝ≥0), v ≤ 1)
  (q : ℝ≥0) (x z : ℝ)
local notation "γ" => (gaussianReal 0 q)
local notation "π(" ρ "," q ")" =>
  (Measure.prod (ρ : Measure ℝ≥0) (gaussianReal 0 q))
local notation "V" => ((Site →₀ ℝ) × ℝ)
local notation "Q(" ξ ")" => (NNReal.mk (siteVariance ξ) siteVariance_nonneg)
variable {O : Type} [CommRing O] (J₀ : ConvexLogVolume O) (g : LocalPerm) (ξ : Site →₀ ℝ)
  (test : ∀ (g : LocalPerm) (ξ : Site →₀ ℝ) (x z : ℝ),
    J₀.pairLogVolume (frame g (ξ,x)) z = ∫ v, normalMax (v * Q(ξ)) x z ∂ρ)

include small test in
theorem pair_step :
    dim (J₀.step (frame g (ξ,x))) = (π(ρ,Q(ξ))).real {z | -x ≤ sample z} := by
  have e (n : ℕ) (z : ℝ) :
      J₀.pairLogVolume ((n:ℝ≥0) • frame g (ξ,x)) z =
        ∫ w, max (n*(x+sample w)) z ∂π(ρ,Q(ξ)) := by
    rw [← frame_smul]
    change J₀.pairLogVolume (frame g ((((n:ℝ≥0):ℝ)) • ξ,((n:ℝ≥0):ℝ)*x)) z = _
    rw [test,NNReal.coe_natCast,← scale_max small]
    have u : Q(((n:ℝ) • ξ)) = NNReal.mk ((n:ℝ)^2) (sq_nonneg _) * Q(ξ) :=
      NNReal.eq (siteVariance_smul (n:ℝ))
    rw [u]
  have lim := Edge.pair_reading J₀ (frame g (ξ,x))
  simp_rw [e] at lim
  exact tendsto_nhds_unique lim (layer_reference x sample_measurable
    (sample_integrable small Q(ξ)))

variable {K : Type} [Field K] (W : GaussianLogVolume K)

include small in
theorem raw_step
    (test : ∀ (g : LocalPerm) (ξ : Site →₀ ℝ) (x z : ℝ),
    W.pairLogVolume (frame g (ξ,x)) z = ∫ v, normalMax (v * Q(ξ)) x z ∂ρ) :
    dim ((W.filtration (g • ofCoeffs ξ)).step x) =
      (π(ρ,Q(ξ))).real {p | x ≤ sample p} := by
  change dim (W.stepInClosure (frame g (ξ,-x))) = _
  rw [GaussianLogVolume.dim_stepInClosure,pair_step small _ _ g ξ test,neg_neg]

theorem rescaled_projection :
    (Frame.rescaled ρ : Measure (Site → ℝ)).map (fun ω => Finsupp.linearCombination ℝ ω ξ) =
      (π(ρ,Q(ξ))).map sample := by
  rw [Frame.project]
  let f := fun ω : Site → ℝ => Finsupp.linearCombination ℝ ω ξ
  have m : Measurable f := Finset.measurable_sum _ fun _ _ =>
    measurable_const.mul (measurable_pi_apply _)
  have hp : (Measure.prod (ρ : Measure ℝ≥0) SiteLaw.law).map (Prod.map id f) = π(ρ,Q(ξ)) := by
    rw [← Measure.map_prod_map _ _ measurable_id m,Measure.map_id]
    unfold f
    rw [SiteLaw.projection]
  rw [← hp,Measure.map_map sample_measurable (measurable_id.prodMap m)]
  rfl

end HeightGeometry.Scales
