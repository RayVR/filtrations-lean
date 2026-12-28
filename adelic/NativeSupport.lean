import NativeWindow
import TailSupport

/-!
# No variance above one occurs before normalization

Choose the magnitude of a binary coefficient equal to the
threshold in standard units. This gives the sharp exponent.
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

local notation "m₀(" s ")" => (Measure.real π(ρ,1) (Set.ofPred (fun w => s ≤ sample w)))

theorem bit_variance : siteVariance std = 1 := by
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [siteVariance,Finsupp.sum_single_index (by simp)]
  change (Real.sqrt (Real.log 2))⁻¹ ^ 2 * Real.log ((2:ℕ):ℝ) = _
  rw [Nat.cast_ofNat,inv_pow,Real.sq_sqrt pos.le,inv_mul_cancel₀ pos.ne']

theorem multiple_variance (s : ℝ) : siteVariance (s • std) = s^2 := by
  rw [siteVariance_smul,bit_variance,mul_one]

theorem scaled_tail {s : ℝ} (pos : 0 < s) :
    m₀(s) = T₀(s • std,s^2) := by
  have e : (gaussianReal 0 1).map (fun z => s*z) = gaussianReal 0 Q(s • std) := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    exact congrArg (gaussianReal 0) (NNReal.eq (multiple_variance s).symm)
  have pe : (π(ρ,1)).map (Prod.map id (fun z => s*z)) = π(ρ,Q(s • std)) := by
    rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop),Measure.map_id,e]
  rw [Measure.real_def,Measure.real_def,← pe,Measure.map_apply
    (measurable_id.prodMap (by fun_prop)) (measurableSet_le measurable_const sample_measurable)]
  refine congrArg ENNReal.toReal (congrArg _ (Set.ext fun p => ?_))
  change s ≤ Real.sqrt (p.1:ℝ) * p.2 ↔ s^2 ≤ Real.sqrt (p.1:ℝ) * (s*p.2)
  rw [sq,mul_left_comm (Real.sqrt _),mul_le_mul_iff_right₀ pos]

theorem native_support (h : RawRanks F ρ) :
    ∀ᵐ v ∂(ρ : Measure ℝ≥0), v ≤ 1 := by
  apply tail_support (c := 1) (by norm_num)
  intro s hs
  rw [scaled_tail hs]
  refine (rank_upper F _ _ h).trans_eq ?_
  rw [multiple_variance,NNReal.coe_one]
  congr 1
  ring

end HeightGeometry.Scales
