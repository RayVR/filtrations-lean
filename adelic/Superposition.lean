import NormalizedSweeps

/-!
# A superposition theorem for entire arithmetic sweep tables

Start with any public invariant mean construction. For an admissible
variance law, one model realizes the desired integral on all
integral systems at once. Even the local frames may differ.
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

include k in
theorem superposition
    (m : mean₀(ρ) = 1) (u : range₀(ρ,b)) (l : Real.exp (-5) ≤ test(ρ,b)) :
    ∃ B : AdelicModel K, FrameLaw B (Frame.rescaled ρ) ∧
      ∀ {I J : Type} [Fintype I] [Fintype J] (p : Matrix I J (𝓞 K)),
        ∀ (d : ℕ+) (g : J → LocalPerm) (z : J → V),
          arithmeticSweep B p d g z =
            ∫ v : ℝ≥0, arithmeticSweep base p d g (line z (NNReal.sqrt v)) ∂ρ := by
  let c := NNReal.sqrt b
  have e : c^2 = b := NNReal.sq_sqrt _
  have hc : 0 < c := NNReal.sqrt_pos.mpr (zero_lt_one.trans_le (mean_le_ceiling u m))
  have ub := (scaled_small (ρ := ρ) hc).mpr (by rwa [e])
  have lb : Real.exp (-5) ≤ ∫ v, gap v ∂(dilate ρ c⁻¹) := by rwa [scaled_gap,e]
  obtain ⟨L,avg⟩ := extend_integral (dilate ρ c⁻¹)
  let G := integrated ub avg h lb
  have w : RawRanks G (dilate ρ c⁻¹) := by
    intro ξ t
    simpa only [one_smul] using! raw_step ub t (1:LocalPerm) ξ G.toGaussianLogVolume
      (fun g y r s => integrated_pair ub avg g y r s h lb)
  have eq : dilate (dilate ρ c⁻¹) G.normalizingFactor = ρ := by
    rw [fixed_units G hc m w]
    simpa using dilate_inverse (ρ := ρ) c⁻¹ (inv_ne_zero hc.ne')
  obtain ⟨β,j,_⟩ := Prices.realize_extreme G 0
  refine ⟨Prices.realize G j,?_,?_⟩
  · have law := (normalize_test G j).mpr w
    rwa [eq] at law
  intro I J _ _ p d g z
  have unit : (source).normalizingFactor = 1 := Edge.scale_one h.1 h.2.1
  have q := normalized_sweep ub avg source k d p G j unit (fun _ => rfl) g z
  rwa [eq] at q

include h k in
theorem same_ratios {σ : ProbabilityMeasure ℝ≥0} {b' : ℝ≥0}
    (m : mean₀(ρ) = 1) (u : range₀(ρ,b)) (l : Real.exp (-5) ≤ test(ρ,b))
    (m' : mean₀(σ) = 1) (u' : range₀(σ,b')) (l' : Real.exp (-5) ≤ test(σ,b'))
    (r : ratio(ρ) = ratio(σ)) :
    ∃ A B : AdelicModel K, FrameLaw A (Frame.rescaled ρ) ∧ FrameLaw B (Frame.rescaled σ) ∧
      ∀ {I J : Type} [Fintype I] [Fintype J] (p : Matrix I J (𝓞 K)),
        ∀ (d : ℕ+) (g : J → LocalPerm) (z : J → V), (∀ j, (z j).2 = 0) →
          arithmeticSweep A p d g z = arithmeticSweep B p d g z := by
  obtain ⟨A,w,e⟩ := superposition h k m u l
  obtain ⟨B,q,f⟩ := superposition h k m' u' l'
  refine ⟨A,B,w,q,?_⟩
  intro I J _ _ p d g z a
  rw [e,f,average_unshifted _ _ _ _ _ _ a,average_unshifted _ _ _ _ _ _ a,r]

end HeightGeometry.Scales
