import ScaledPairs
import New.Model.Gaussian.Main

/-!
# The log volume of a row of two ones

The formula holds for both the global and local ranks.
It applies to any generalized limit on the scale filter.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter NumberField IsDedekindDomain Discrete
  Discrete.PartitionProfile ValuedModule Tensor Gaussian Gaussian.GaussianRank
  Gaussian.RankFamily Real Topology
open scoped NNReal House

namespace HeightGeometry.Edge
open Lines

variable {K O : Type} [Field K] [CommRing O] (g : LocalPerm) (ξ η : Site →₀ ℝ)
local notation "R" => RankFamily K
local notation "L" => smallScaleFilter K
local notation "M" => ((RankFamily K → ℝ) →ₗ[ℝ] ℝ)
local notation "q" => qdiff ξ η
local notation "J" => (Unit ⊕ Unit)


theorem raw_rank (N : GaussianRank O) (c : ℝ≥0) (u v : ℝ) :
    N.rankAllOnes (0 : Unit → Label) (c • (frame g ∘ two (ξ,u) (η,v))) =
    joinC N g ((c:ℝ) • ξ,c*u) ((c:ℝ) • η,c*v) := by
  unfold joinC cols
  congr 1
  · funext i
    rw [show flip 0 = (0,0) from by simp [flip],frame_zero]
    rfl
  funext i
  cases i <;> simp only [Pi.smul_apply,Function.comp_apply,two,Sum.elim_inl,Sum.elim_inr,
    ← frame_smul] <;> rfl

theorem limit_row (N : RankFamily K → GaussianRank O) (u v : ℝ) :
    Tendsto (fun i => (N i).dilationSlope i.scale
      (Matrix.of (fun (_ : Unit) (_ : J) => (1:O))) (frame g ∘ two (ξ,u) (η,v)))
      L (𝓝 (normalMax q u v)) := by
  have e (i : R) : (N i).dilationSlope i.scale
      (Matrix.of (fun (_ : Unit) (_ : J) => (1:O))) (frame g ∘ two (ξ,u) (η,v)) =
      (joinC (N i) g ((i.scale:ℝ) • ξ,i.scale*u) ((i.scale:ℝ) • η,i.scale*v)-1)/i.scale := by
    rw [← raw_rank]
    simp [dilationSlope,rankAllOnes]
  simp_rw [e]
  exact slope_limit g ξ η tendsto_scale N u v

variable {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ}
  (lim : (smallScaleFilter K).IsGeneralizedLimit μ)
  (sym : ∀ c : UnitPair, ∀ f, (smallScaleFilter K).BoundedAtFilter f →
    μ (f ∘ RankFamily.rotate c) = μ f)
  (N : RankFamily K → GaussianRank O)
  (rot : ∀ c i, N (RankFamily.rotate c i) = (N i).rotate c)

theorem log_row (u v : ℝ) :
    (meanDilationSlope N lim sym rot).vol
      (Matrix.of (fun (_ : Unit) (_ : J) => (1:O))) (frame g ∘ two (ξ,u) (η,v)) =
        normalMax q u v :=
  lim.apply_eq_of_tendsto (limit_row g ξ η N u v)

theorem log_pair (u v : ℝ) :
    (meanDilationSlope N lim sym rot).pairLogVolume (frame g (ξ,u)) v =
      normalMax ⟨siteVariance ξ,siteVariance_nonneg⟩ u v := by
  have eq := log_row g ξ 0 lim sym N rot u v
  have e : qdiff ξ 0 = ⟨siteVariance ξ,siteVariance_nonneg⟩ := by
    apply NNReal.eq
    change siteVariance (ξ-0) = siteVariance ξ
    rw [sub_zero]
  have border : (1 : Matrix Unit Unit O).bordered =
      Matrix.of (fun (_ : Unit) (_ : J) => (1:O)) := by simp [← Matrix.ext_iff]
  rw [e] at eq
  rw [ValuedModule.LogVolume.pairLogVolume,border]
  refine Eq.trans ?_ eq
  congr 1
  funext i
  cases i <;> simp [two]

end HeightGeometry.Edge
