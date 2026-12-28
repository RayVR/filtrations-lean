import ZeroScore

/-!
# Identical sweep tables without shifts can hide different geometry

The equality holds for all moduli, all integral matrices, and
all choices of a frame in each column. One moving reference
already distinguishes the models.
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

open Branch
local notation "T" => (Unit ⊕ Unit)
local notation "ones" => (Matrix.of fun (_ : Unit) (_ : T) => (1:𝓞 K))
local notation "label(" t ")" => (pairOf (std,(0:ℝ)) ((0:Site →₀ ℝ),t))
local notation "width(" A "," d "," t ")" =>
  (arithmeticSweep A ones d (fun _ => 1) label(t))
local notation "eps(" n ")" => (1 / ((n:ℝ)+1))

theorem zero_atoms : mass(lhs₀) = 1/3 ∧ mass(rhs₀) = 0 := by
  change (third₀ • (Measure.dirac a₀ + Measure.dirac a₀ + Measure.dirac 0) :
    Measure ℝ≥0).real {0} = 1/3 ∧ (third₀ • (Measure.dirac a₁ + Measure.dirac a₁ +
    Measure.dirac a₂) : Measure ℝ≥0).real {0} = 0
  norm_num [Measure.real_def,_root_.smul_apply,_root_.add_apply,Set.indicator]

variable (K) in
theorem unshifted_limits :
    ∃ A B : AdelicModel K, FrameLaw A (Frame.rescaled lhs₀) ∧
      FrameLaw B (Frame.rescaled rhs₀) ∧ r(A,0) = 2/3 ∧ r(B,0) = 1/2 ∧
      (∀ {I J : Type} [Fintype I] [Fintype J] (p : Matrix I J (𝓞 K))
        (d : ℕ+) (g : J → LocalPerm) (z : J → V), (∀ j, (z j).2 = 0) →
          arithmeticSweep A p d g z = arithmeticSweep B p d g z) ∧
      (¬ ∃ f : A.M.Hom B.M, PreservesMarks A B f) ∧
      ∀ d : ℕ+, 1 < d →
        Tendsto (fun n : ℕ => (width(A,d,(-eps(n))) - width(B,d,(-eps(n)))) / eps(n))
          atTop (𝓝 (Real.log d / 3)) := by
  obtain ⟨μ,h⟩ := Slopes.exists_admissible K
  obtain ⟨α,k,_⟩ := Prices.realize_extreme (Slopes.family h) 0
  obtain ⟨m,m',u,u',l,l',e,_⟩ := triples
  obtain ⟨A,B,i,j,s⟩ := same_ratios h k m u l m' u' l' e
  have a : r(A,0) = 2/3 := by rw [zero_rank A i,zero_atoms.1]; norm_num
  have b : r(B,0) = 1/2 := by rw [zero_rank B j,zero_atoms.2]; norm_num
  refine ⟨A,B,i,j,a,b,s,?_,?_⟩
  · rintro ⟨f,hf⟩
    have e : r(B,0) = r(A,0) :=
      (congrArg dim (hf (ofCoeffs std,0))).symm.trans (f.dim_app _)
    linarith only [a,b,e]
  intro d hd
  have eq : width(A,d,0) = width(B,d,0) :=
    s _ _ _ _ (by rintro (⟨⟩|⟨⟩) <;> rfl)
  have t := (binary_derivative A d hd 0).sub (binary_derivative B d hd 0)
  rw [a,b,show Real.log d * (2*(2/3)-1) - Real.log d * (2*(1/2)-1) =
    Real.log d / 3 by ring] at t
  refine t.congr fun n => ?_
  simp only [eq,zero_sub]
  ring

end HeightGeometry.Scales
