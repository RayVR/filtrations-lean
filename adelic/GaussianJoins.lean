import LinearJoins
import RowJoins
import SiteGaussian

/-!
# A formula for all finite joins in a common frame

The rank axioms first give the price of one segment.
The other steps use the same product of independent real
normal variables for all lists, primes and means.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter NumberField IsDedekindDomain Discrete
  Discrete.PartitionProfile ValuedModule Tensor Gaussian Gaussian.GaussianRank
  Gaussian.RankFamily Real Topology MetricLattice ValuedLattice Matrix
open scoped NNReal House

namespace HeightGeometry.SiteLaw
open Lines Joins

variable {I : Type} [Fintype I] [Nonempty I]
  {K O : Type} [Field K] [CommRing O] (g : LocalPerm)
local notation "V" => ((Site →₀ ℝ) × ℝ)
local notation "Samples" => (Site → ℝ)

variable {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ}
  (lim : (smallScaleFilter K).IsGeneralizedLimit μ)
  (sym : ∀ c : UnitPair, ∀ f, (smallScaleFilter K).BoundedAtFilter f →
    μ (f ∘ RankFamily.rotate c) = μ f)
  (N : RankFamily K → GaussianRank O)
  (rot : ∀ c i, N (RankFamily.rotate c i) = (N i).rotate c)
local notation "W" => meanDilationSlope N lim sym rot

theorem pair_expect (x : V) :
    val ((W).lattice (frame g 0) ⊔ (W).lattice (frame g x)) = ∫ ω, max 0 (score ω x) ∂law := by
  obtain ⟨ξ,t⟩ := x
  have k := (W).val_lattice_sup_ball (frame g (ξ,t)) 0
  rw [(W).ball_eq_lattice,Int.cast_zero,neg_zero,Edge.log_pair] at k
  change val ((W).lattice (frame g (0,0)) ⊔ (W).lattice (frame g (ξ,t))) = _
  rw [frame_zero,sup_comm,k]
  change (∫ z, max (t+z) 0 ∂gaussianReal 0 ⟨siteVariance ξ,siteVariance_nonneg⟩) = _
  erw [← projection ξ]
  have m : Measurable (fun ω : Samples => Finsupp.linearCombination ℝ ω ξ) :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  rw [integral_map m.aemeasurable (by fun_prop)]
  apply integral_congr_ae
  refine .of_forall fun ω => ?_
  exact (max_comm _ _).trans (congrArg (max (0:ℝ)) (add_comm t (Finsupp.linearCombination ℝ ω ξ)))

theorem join_expect (A : I → V) :
    val (supAll (((W).lattice ∘ frame g) ∘ A)) = ∫ ω, supAll (fun i => score ω (A i)) ∂law :=
  (frame_joins (W) g).expect measurable_score integrable_score unit_score
    (pair_expect g lim sym N rot) A

end HeightGeometry.SiteLaw
