import ThreeScales

/-!
# What the zero threshold detects

At a normalized binary site an atom of variance zero raises
the closed upper-tail probability by half the atom's mass.
-/

noncomputable section
open NumberField ValuedModule RankModule Filter Topology Set
  MeasureTheory ProbabilityTheory Discrete Discrete.PartitionProfile Gaussian
open scoped NNReal
namespace HeightGeometry.Scales
open Tower Gaussian.RankFamily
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


local notation "upper(" ρ ")" => (essSup id (ρ : Measure ℝ≥0))
local notation "range₀(" ρ "," b ")" => (Filter.Eventually (fun v => v ≤ b) (ae (ρ : Measure ℝ≥0)))
local notation "test(" ρ "," b ")" => (∫ v : ℝ≥0, gap (v / b) ∂(ρ : ProbabilityMeasure ℝ≥0))
variable {b : ℝ≥0}

variable {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ} (h : Slopes.Admissible μ)
  {a : (Slopes.family h).model.Definable → ℝ} (k : Prices.Allowed (Slopes.family h).localLattices a)
local notation "source" => (Slopes.family h)
local notation "base" => (Prices.realize source k)
local notation "ratio(" ρ ")" =>
  (∫ v : ℝ≥0, ((NNReal.sqrt v):ℝ) ∂(ρ : ProbabilityMeasure ℝ≥0))

open scoped ENNReal
local notation "third₀" => (ENNReal.ofReal (1/3))
local notation "a₀" => ((3:ℝ≥0)/2)
local notation "a₁" => ((1:ℝ≥0)/6)
local notation "a₂" => ((8:ℝ≥0)/3)
local notation "lhs₀" => (third a₀ 0)
local notation "rhs₀" => (third a₁ a₂)

local notation "Z" => (gaussianReal 0 1)
local notation "std" => (Finsupp.single ((2,0):Site) (Real.sqrt (Real.log 2))⁻¹)
local notation "r(" A "," t ")" =>
  (dim (RealFiltration.step (GaussianModel.filtration (AdelicModel.toGaussianModel A)
    (ofCoeffs std)) t))
local notation "mass(" ρ ")" => (Measure.real (ρ : Measure ℝ≥0) (singleton 0))

theorem normal_half : (Z).real (Ici 0) = 1 / 2 := by
  let : NullSingletonClass Z := nullSingletonClass_gaussianReal one_ne_zero
  have same : (Z).real (Ioi 0) = (Z).real (Iio 0) := by
    have e := congrArg (fun m : Measure ℝ => m.real (Ioi 0))
      (gaussianReal_map_neg (μ := 0) (v := 1))
    rw [neg_zero,Measure.real_def,Measure.map_apply (by fun_prop) measurableSet_Ioi] at e
    have eq : (fun x : ℝ => -x) ⁻¹' Ioi 0 = Iio 0 := by ext; simp
    rw [eq] at e
    exact e.symm
  rw [measureReal_congr Ioi_ae_eq_Ici,← compl_Ici,measureReal_compl measurableSet_Ici,
    probReal_univ] at same
  linarith

theorem zero_mass (ρ : ProbabilityMeasure ℝ≥0) :
    (π(ρ,1)).real {p | 0 ≤ sample p} = (1+mass(ρ))/2 := by
  have eq : {p | 0 ≤ sample p} =
      (univ ×ˢ Ici 0) ∪ (({0} : Set ℝ≥0) ×ˢ Iio (0:ℝ)) := by
    ext ⟨v,x⟩
    by_cases e : v = 0
    · simp [sample,e,le_or_gt]
    have s := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_of_ne_zero e))
    simp [sample,e,mul_nonneg_iff_of_pos_left s]
  have dj : Disjoint (univ ×ˢ Ici 0) (({0} : Set ℝ≥0) ×ˢ Iio (0:ℝ)) :=
    Set.disjoint_left.mpr fun p a b => not_lt.mpr (show 0 ≤ p.2 from a.2) b.2
  have m (U : Set ℝ≥0) (W : Set ℝ) :
      (π(ρ,1)).real (U ×ˢ W) = (ρ : Measure ℝ≥0).real U * (Z).real W := by
    rw [Measure.real_def,Measure.real_def,Measure.real_def,Measure.prod_prod,ENNReal.toReal_mul]
  rw [eq,measureReal_union dj ((measurableSet_singleton _).prod measurableSet_Iio),m,m,
    probReal_univ,← compl_Ici,measureReal_compl measurableSet_Ici,probReal_univ,normal_half]
  ring

theorem zero_rank (A : AdelicModel K) (h : FrameLaw A (Frame.rescaled ρ)) :
    r(A,0) = (1+mass(ρ))/2 := by
  have v : Q(std) = 1 := NNReal.eq bit_variance
  rw [h,rescaled_projection,v,Measure.real_def,Measure.map_apply sample_measurable measurableSet_Ici]
  exact zero_mass ρ

end HeightGeometry.Scales
