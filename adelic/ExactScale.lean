import GaussianRead
import LayerProbability

/-!
# Exact normalization of the model obtained from mean slopes

The second moment of every unscaled profile equals its
nominal variance. In particular the normalization on a
fair coin gives the factor one.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter NumberField IsDedekindDomain Discrete
  Discrete.PartitionProfile ValuedModule Tensor Gaussian Gaussian.GaussianRank
  Gaussian.RankFamily Real Topology
open scoped NNReal House

namespace HeightGeometry.Edge
open Lines

variable {K O : Type} [Field K] [CommRing O] (g : LocalPerm) (ξ η : Site →₀ ℝ)

open RankModule MetricLattice PlaceModule

variable {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ}
  (lim : (smallScaleFilter K).IsGeneralizedLimit μ)
  (sym : ∀ c : UnitPair, ∀ f, (smallScaleFilter K).BoundedAtFilter f →
    μ (f ∘ RankFamily.rotate c) = μ f)
local notation "W" => gaussianMeanSlope lim sym


theorem before_scale (s : ℝ) :
    dim (((W).filtration (g • ofCoeffs ξ)).step s) =
      (gaussianReal 0 ⟨siteVariance ξ,siteVariance_nonneg⟩).real (Set.Ici s) := by
  change dim ((W).stepInClosure (frame g (ξ,-s))) = _
  rw [GaussianLogVolume.dim_stepInClosure]
  have eq := step_from_rank g ξ lim sym RankFamily.rank (fun _ _ => rfl) (-s)
  rw [neg_neg] at eq
  exact eq

theorem nominal_variance :
    ‖(W).filtration (g • ofCoeffs ξ)‖^2 = siteVariance ξ := by
  apply FlatLaw.normal_norm (q := ⟨siteVariance ξ,siteVariance_nonneg⟩) _ (before_scale g ξ lim sym)
  change dim (⊤ : (W).model.M.Sub Unit) = 1
  rw [dim_top]
  simp

theorem coin :
    ‖(W).filtration (block 1 {(2,0)})‖^2 = log 2 := by
  let p : Site := (2,0)
  let w : Site →₀ ℝ := Finsupp.indicator {p} fun _ _ => 1
  have eq : w = Finsupp.single p 1 := by
    ext j
    by_cases e : j = p
    · simp [e,w]
    simp [w,e]
  have h := nominal_variance 1 w lim sym
  rw [one_smul] at h
  change ‖(W).filtration (ofCoeffs w)‖^2 = _
  rw [h,eq]
  simp [siteVariance,p]

theorem scale_one : (W).normalizingFactor = 1 := by
  apply NNReal.eq
  change √(log 2) / ‖(W).filtration (block 1 {(2,0)})‖ = 1
  have pos := (W).norm_filtration_coin_pos
  rw [← coin lim sym,Real.sqrt_sq pos.le,div_self pos.ne']

theorem model_law (s : ℝ) :
    dim (((W).model.filtration (g • ofCoeffs ξ)).step s) =
      (gaussianReal 0 ⟨siteVariance ξ,siteVariance_nonneg⟩).real (Set.Ici s) := by
  change dim (((W).filtration ((W).normalizingFactor • (g • ofCoeffs ξ))).step s) = _
  rw [scale_one,one_smul,before_scale]

theorem model_variance :
    ‖(W).model.filtration (g • ofCoeffs ξ)‖^2 = siteVariance ξ := by
  change ‖(W).filtration ((W).normalizingFactor • (g • ofCoeffs ξ))‖^2 = _
  rw [scale_one,one_smul,nominal_variance]

end HeightGeometry.Edge
