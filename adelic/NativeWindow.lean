import NativeRanks
import ModelSweep

/-!
# The raw rank profile controls each pair with a scalar reference

The upper estimate applies at all translates and at all positive scales.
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

theorem ref_price :
    W₀(ξ,x,t) = H₀(ξ,x,t) - t := by
  rw [excess_eq,Fintype.card_unit,Nat.cast_one,one_mul]
  rfl

theorem ref_window (h : RawRanks F ρ) :
    Windows.profile J D₀ p₀(ξ,x) t = T₀(ξ,t-x) := by
  unfold Windows.profile cutRank sections
  rw [← GaussianLogVolume.dim_span_step,Sub.box_unit,Sub.map_one,← h]
  change dim ((J).stepInClosure ((-t) +ᵥ frame u₀ (ξ,x))) =
    dim ((J).stepInClosure (ofCoeffs ξ,-(t-x)))
  rw [Label.vadd_def]
  simp [frame]
  ring_nf

theorem ref_bounds (h : RawRanks F ρ) :
    Bounds (fun t => W₀(ξ,x,t)) (fun t => T₀(ξ,t-x)) := by
  have e := secants D₀ J p₀(ξ,x)
  rwa [funext (ref_window x F ξ · h)] at e

theorem ref_nonneg (h : RawRanks F ρ) : 0 ≤ W₀(ξ,x,t) := by
  have l := end_positive D₀ J p₀(ξ,x)
  apply le_of_tendsto l
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop t)] with m hm
  exact sub_nonneg.mp (((ref_bounds x F ξ h) hm).1.trans' (mul_nonneg
    (sub_pos.mpr hm).le measureReal_nonneg))

theorem ref_upper :
    W₀(ξ,x,t) ≤ Real.exp (x-t+siteVariance ξ/2) := by
  have e := (J).pairLogVolume_zero_le u₀ (ξ,x-t)
  have f : (-t) +ᵥ p₀(ξ,x) = p₀(ξ,x-t) := by
    funext i
    change (-t) +ᵥ frame u₀ (ξ,x) = frame u₀ (ξ,x-t)
    rw [Label.vadd_def]
    simp [frame,sub_eq_add_neg]
  unfold excess
  rw [f]
  exact e

theorem rank_upper (h : RawRanks F ρ) :
    T₀(ξ,t) ≤ Real.exp (1-t+siteVariance ξ/2) := by
  have lo := ((ref_bounds 0 F ξ h) (show t-1 < t by linarith)).1
  dsimp only at lo
  rw [sub_zero,show t-(t-1)=1 by ring,one_mul] at lo
  refine lo.trans ((sub_le_self _ (ref_nonneg 0 F ξ t h)).trans ?_)
  rw [show 1-t=0-(t-1) by ring]
  exact ref_upper _ _ _ _

end HeightGeometry.Scales
