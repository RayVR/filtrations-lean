import HeightFromAngles

/-!
# Independence of the integral representative

Every nonzero tuple over the field has an integral
representative. All such representatives give the
same limit of metric measurements.
-/

noncomputable section
open Discrete Discrete.PartitionProfile Function Set Filter Module NumberField
  RankModule RealFiltration CatZeroCone MetricLattice Topology
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Marks
open Observations Powers
variable {L K : Type} [Field L] [NumberField L] [Field K]
open Gaussian Gaussian.RankFamily
variable {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ}
  (lim : (smallScaleFilter K).IsGeneralizedLimit μ)
  (sym : ∀ c : UnitPair, ∀ f, (smallScaleFilter K).BoundedAtFilter f →
    μ (f ∘ RankFamily.rotate c) = μ f)
local notation "W" => GaussianLogVolume.model (gaussianMeanSlope lim sym)

variable {ι : Type} [Fintype ι]

theorem integral (y : ι → L) :
    ∃ c : L, c ≠ 0 ∧ ∃ x : ι → 𝓞 L, liftTuple x = c • y := by
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 L)) y
  choose x hx using h
  exact ⟨algebraMap (𝓞 L) L d.val,
    RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.ne_zero d.property),
    x,funext fun i => (hx i).trans (Algebra.smul_def d.val (y i))⟩

theorem change_scale {y : ι → L} {c : L} (hc : c ≠ 0)
    {x : ι → 𝓞 L} (e : liftTuple x = c • y) :
    absLogHeight (liftTuple x) = absLogHeight y := by
  rw [e,absLogHeight_eq_logHeight_div_finrank y]
  exact absLogHeight_mul_map_eq_div (RingHom.id L) y hc

theorem at_all_points (L : Type) [Field L] [NumberField L] :
    ∃ C : Ideal (𝓞 L) → (W).M.Sub Unit,
      (∀ I : Ideal (𝓞 L), I ≠ ⊥ → dim (C I) = 1/2) ∧
      ∀ (ι : Type) [Fintype ι] (y : ι → L), y ≠ 0 →
        ∀ (x : ι → 𝓞 L) (c : L), c ≠ 0 → liftTuple x = c • y →
        Tendsto (fun n : ℕ =>
          reading (C ⊤) (C (Ideal.span {probe x n})) / n -
            reading (C ⊤) (C (Ideal.span (Set.range x))))
          atTop (𝓝 (absLogHeight y)) := by
  obtain ⟨C,half,rate⟩ := projective_height lim sym L
  refine ⟨C,half,?_⟩
  intro ι _ y hy x c hc e
  have ne : x ≠ 0 := by
    intro z
    have h : liftTuple x = 0 := by ext; simp [liftTuple,z]
    exact smul_ne_zero hc hy (e.symm.trans h)
  rw [← change_scale hc e]
  exact rate ι x ne

end HeightGeometry.Marks
