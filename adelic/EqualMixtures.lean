import TwoPointScale

/-!
# Two variances after normalization

Each equal mixture with mean one occurs in the public model class.
One binary profile separates any two of these distributions.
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
local notation "score(" A "," t ")" =>
  (dim (RealFiltration.step (GaussianModel.filtration (AdelicModel.toGaussianModel A)
    (ofCoeffs std)) t))

theorem equal_family (K : Type) [Field K] [NumberField K]
    (u : x₂ ≤ x₁) (s : x₁+x₂ = 2) :
    ∃ G : LocalLogVolumeFamily K, ∀ {η} (p : Prices.Allowed G.localLattices η),
      Tower.FrameLaw (Prices.realize G p) (Frame.rescaled (two x₁ x₂)) := by
  have h : 0 < x₁ := by
    by_contra! ne
    have e : x₁ = 0 := le_antisymm ne (bot_le : (0:ℝ≥0) ≤ _)
    have f : x₂ = 0 := le_antisymm (u.trans ne) (bot_le : (0:ℝ≥0) ≤ _)
    norm_num [e,f] at s
  obtain ⟨G,w⟩ := two_law (x₂/x₁) K ((div_le_one h).mpr u)
  have m := normalization G w
  rw [two_integral,NNReal.coe_one,NNReal.coe_div] at m
  have r : (x₁:ℝ) + (x₂:ℝ) = 2 := by exact_mod_cast s
  have pos : 0 < (x₁:ℝ) := h
  have avg : (1 + (x₂:ℝ)/(x₁:ℝ))/2 = 1 / (x₁:ℝ) := by
    field_simp
    linarith
  rw [avg,← mul_div_assoc,mul_one,div_eq_iff pos.ne',one_mul] at m
  have eq : G.normalizingFactor ^ 2 = x₁ := by
    apply NNReal.eq
    simpa only [NNReal.coe_pow] using m
  refine ⟨G,fun {_} p => ?_⟩
  have l := (normalize_test G p).mpr w
  rw [two_dilate,eq,mul_one,mul_div_cancel₀ _ h.ne'] at l
  exact l

theorem equal_model (K : Type) [Field K] [NumberField K]
    (u : x₂ ≤ x₁) (s : x₁+x₂ = 2) :
    ∃ A : AdelicModel K, Tower.FrameLaw A (Frame.rescaled (two x₁ x₂)) := by
  obtain ⟨G,h⟩ := equal_family x₁ x₂ K u s
  obtain ⟨η,k,_⟩ := Prices.realize_extreme G 0
  exact ⟨_,h k⟩

theorem different_ones {x y z w : ℝ≥0} (le : y ≤ x) (lt : x < z) (l : w < z) :
    two x y ≠ two z w := by
  have k := two_mass (s := Ici z) (mem_Ici.mpr le_rfl) (notMem_Ici.mpr l)
  intro e
  rw [← e] at k
  change (half₀ • (Measure.dirac x + Measure.dirac y) : Measure ℝ≥0).real (Ici z) = _ at k
  simp [Measure.real_def,_root_.smul_apply,_root_.add_apply,
    Set.indicator,lt.not_ge,(le.trans_lt lt).not_ge] at k

theorem separated {A B : AdelicModel K} {x y z w : ℝ≥0}
    (a : Tower.FrameLaw A (Frame.rescaled (two x y)))
    (b : Tower.FrameLaw B (Frame.rescaled (two z w)))
    (le : y ≤ x) (lt : x < z) (l : w < z) :
    ∃ t : ℝ, score(A,t) ≠ score(B,t) := by
  by_contra! same
  exact different_ones le lt l (Frame.variance_unique B ((Frame.binary_test A B a).mpr same) b)

end HeightGeometry.Scales
