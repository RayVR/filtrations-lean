import NativeSupport
import HingeSecants

/-!
# Exact pair prices and all possible raw laws

The normalization and the two inequalities suffice for an entire
family of local log volumes, on every number field.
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
variable {K : Type} [Field K] [NumberField K] (F : LocalLogVolumeFamily K)
  {η : F.model.Definable → ℝ} (p : Prices.Allowed F.localLattices η)
local notation "A₀" => (Prices.realize F p)
local notation "C" => (GaussianLogVolume.normalizingFactor (LocalLogVolumeFamily.toGaussianLogVolume F))
local notation "ν(" ρ ")" => (Frame.rescaled (dilate ρ C))
local notation "mean₀(" ρ ")" => (∫ v : ℝ≥0, (v:ℝ) ∂(ρ : ProbabilityMeasure ℝ≥0))

open scoped ENNReal
variable (v : ℝ≥0)
local notation "half₀" => (ENNReal.ofReal (1/2))
variable (x₁ x₂ : ℝ≥0)
local notation "std" => (Finsupp.single ((2,0):Site) (Real.sqrt (Real.log 2))⁻¹)

open Windows
variable (ξ : Site →₀ ℝ) (t : ℝ)
local notation "J" => (F.toGaussianLogVolume)
local notation "u₀" => ((1:LocalPerm))
local notation "p₀(" ξ "," x ")" => (fun _ : Unit => frame u₀ (ξ,x))
local notation "D₀" => (1:Matrix Unit Unit K)
local notation "W₀(" ξ "," x "," t ")" => (Windows.excess J D₀ p₀(ξ,x) t)
local notation "H₀(" ξ "," x "," t ")" =>
  (ValuedModule.LogVolume.pairLogVolume (ConvexLogVolume.toLogVolume (GaussianLogVolume.toConvexLogVolume J)) (frame u₀ (ξ,x)) t)
local notation "T₀(" ξ "," t ")" => (Measure.real π(ρ,Q(ξ)) (Set.ofPred (fun w => t ≤ sample w)))

theorem native_pair (h : RawRanks F ρ) :
    H₀(ξ,x,t) = ∫ v, normalMax (v * Q(ξ)) x t ∂ρ := by
  have small := native_support F h
  have i := sample_integrable small Q(ξ)
  have k := Bounds.unique (ref_bounds x F ξ h) (hinge_bounds sample_measurable i x)
    (end_positive D₀ J p₀(ξ,x)) (hinge_end i x)
  have e := congrFun k t
  have j : Integrable (fun z => max (x+sample z) t) π(ρ,Q(ξ)) :=
    ((integrable_const _).add i).sup (integrable_const _)
  dsimp only at e
  rw [ref_price,integral_sub j (integrable_const _),integral_const,probReal_univ,one_smul] at e
  rw [(mixture_max small _ _ _).2]
  exact sub_left_inj.mp e

theorem native_gap (h : RawRanks F ρ) : Real.exp (-5) ≤ ∫ v, gap v ∂ρ := by
  have s := native_support F h
  let ξ₀ := Real.sqrt 12 • std
  have size : siteVariance ξ₀ = 12 :=
    (multiple_variance _).trans (Real.sq_sqrt (by norm_num))
  have eq : Q(ξ₀) = 12 := by
    apply NNReal.eq
    change siteVariance ξ₀ = ((12:ℝ≥0):ℝ)
    simpa using size
  have e := (J).le_pairLogVolume_sub u₀ ξ₀ size
  rw [native_pair 1 F ξ₀ 0 h,native_pair 1 F ξ₀ (-5) h,eq,
    ← integral_sub (mixture_max s 12 1 0).1 (mixture_max s 12 1 (-5)).1] at e
  exact e

theorem raw_iff (K : Type) [Field K] [NumberField K] :
    (∃ G : LocalLogVolumeFamily K, RawRanks G ρ) ↔
      (∀ᵐ v ∂(ρ : Measure ℝ≥0), v ≤ 1) ∧ Real.exp (-5) ≤ ∫ v, gap v ∂ρ := by
  constructor
  · rintro ⟨G,h⟩
    exact ⟨native_support G h,native_gap G h⟩
  rintro ⟨s,g⟩
  exact realize_law s g K

end HeightGeometry.Scales
