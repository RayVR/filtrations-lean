import AverageLoss
import VolumeSpectrum
import RealizedPrices

/-!
# Simultaneous realization at the generic and finite places

Start with a family from the invariant mean construction.
Use one common variance distribution in the product formula.
The result is again a family of local log volumes over the same field.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix Filter Topology
  Discrete Discrete.PartitionProfile Gaussian MeasureTheory ProbabilityTheory
open scoped NNReal House

namespace HeightGeometry.Scales
variable {O : Type} [CommRing O] {I J : Type} [Fintype I] [Fintype J]
  (J₀ : ConvexLogVolume O) (p : Matrix I J O) (s : J → Label)
  {ρ : ProbabilityMeasure ℝ≥0}
  (small : ∀ᵐ v ∂(ρ : Measure ℝ≥0), v ≤ 1)
  {L : (ℝ≥0 → ℝ) →ₗ[ℝ] ℝ}
  (avg : ∀ f : ℝ≥0 → ℝ, Integrable f ρ → L f = ∫ v, f v ∂ρ)
local notation "V" => ((Site →₀ ℝ) × ℝ)
open Lines
variable (H : GaussianLogVolume O)
  (g : LocalPerm) (ξ : Site →₀ ℝ) (x z : ℝ)
local notation "Q(" ξ ")" => (NNReal.mk (siteVariance ξ) siteVariance_nonneg)
local notation "one₀" => (1 : Matrix Unit Unit O)
local notation "pair(" a "," b ")" =>
  (Sum.elim (fun _ : Unit => (a : Label)) (fun _ : Unit => ((0,b) : Label)))
variable {K : Type} [Field K] [NumberField K] (F : LocalLogVolumeFamily K)
local notation "Pl" => (HeightOneSpectrum (𝓞 K))
local notation "Cl" => (𝓞 (AlgebraicClosure K))
variable {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ} (h : Slopes.Admissible μ)
  (lower : Real.exp (-5) ≤ ∫ v, gap v ∂ρ)
local notation "Source" => (Slopes.family h)

theorem base_pair (h : Slopes.Admissible μ) (g : LocalPerm) (ξ : Site →₀ ℝ) (x z : ℝ) :
    (Slopes.family h).pairLogVolume (frame g (ξ,x)) z = normalMax Q(ξ) x z :=
  Edge.log_pair g ξ h.1 h.2.1 RankFamily.rank (fun _ _ => rfl) x z

def integrated (small : ∀ᵐ v ∂(ρ : Measure ℝ≥0), v ≤ 1)
    (avg : ∀ f : ℝ≥0 → ℝ, Integrable f ρ → L f = ∫ v, f v ∂ρ)
    (h : Slopes.Admissible μ) (lower : Real.exp (-5) ≤ ∫ v, gap v ∂ρ) : LocalLogVolumeFamily K where
  toGaussianLogVolume := averageGaussian (Slopes.family h).toGaussianLogVolume small avg
    (base_pair h) lower
  Δ w := averageConvex ((Slopes.family h).Δ w) small avg
  hasOrderGE w n a e := order _ small avg _ _ ((Slopes.family h).hasOrderGE w n a e)
  sum_loss_mem_Icc := by
    intro P I J _ _ p onto s
    exact loss s small avg (Slopes.family h) P p onto

include small avg lower in
theorem integrated_pair :
    (integrated small avg h lower).pairLogVolume (frame g (ξ,x)) z =
      ∫ v, normalMax (v * Q(ξ)) x z ∂ρ :=
  mixed_pair small avg (Source).toGaussianLogVolume g ξ x z (base_pair h)

include small avg lower in
theorem integrated_prime (w : Pl) :
    ((integrated small avg h lower).Δ w).pairLogVolume (frame g (ξ,x)) z =
      ∫ v, normalMax (v * Q(ξ)) x z ∂ρ := by
  change (averageConvex ((Source).Δ w) small avg).pairLogVolume _ _ = _
  rw [averaged_pair]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  rw [path_frame,← scaled_variance]
  exact Edge.log_pair g _ h.1 h.2.1 (fun r => r.rankAt w) (fun _ _ => rfl) x z

include small lower in
theorem simultaneous_pairs (K : Type) [Field K] [NumberField K] :
    ∃ Q : LocalLogVolumeFamily K, ∀ (g : LocalPerm) (ξ : Site →₀ ℝ) (x z : ℝ),
      Q.pairLogVolume (frame g (ξ,x)) z = (∫ v, normalMax (v * Q(ξ)) x z ∂ρ) ∧
      ∀ w, (Q.Δ w).pairLogVolume (frame g (ξ,x)) z = ∫ v, normalMax (v * Q(ξ)) x z ∂ρ := by
  obtain ⟨L,avg⟩ := extend_integral ρ
  obtain ⟨μ,h⟩ := Slopes.exists_admissible K
  exact ⟨integrated small avg h lower,fun g ξ x z =>
    ⟨integrated_pair small avg g ξ x z h lower,integrated_prime small avg g ξ x z h lower⟩⟩

end HeightGeometry.Scales
