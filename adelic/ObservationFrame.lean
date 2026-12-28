import UniformProfile

/-!
# The size and angular law of a uniform observation
-/

noncomputable section
open Discrete Discrete.PartitionProfile Function Set Filter
  RankModule RealFiltration CatZeroCone MetricLattice
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Observations
variable {A B C : Type} {X : SampleSpace → A} {Y : SampleSpace → B}
  {Z : SampleSpace → C} {I J : Finset Site} {g : LocalPerm}

variable {K : Type} [Field K]
open Gaussian Gaussian.RankFamily
variable {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ}
  (lim : (smallScaleFilter K).IsGeneralizedLimit μ)
  (sym : ∀ c : UnitPair, ∀ f, (smallScaleFilter K).BoundedAtFilter f →
    μ (f ∘ RankFamily.rotate c) = μ f)
local notation "W" => GaussianLogVolume.model (gaussianMeanSlope lim sym)
local notation "Vec" => (Site →₀ ℝ)

def axis (I : Finset Site) : Vec := Finsupp.indicator I fun _ _ => 1

theorem axis_val (I : Finset Site) :
    siteVariance (axis I) = Real.log (Nat.card (Pattern I)) := by
  have sub : (axis I).support ⊆ I := Finsupp.support_indicator_subset I _
  rw [siteVariance,Finsupp.sum_of_support_subset _ sub _ (by simp),← Finset.sum_attach]
  unfold Pattern Discrete.Symbol
  rw [Nat.card_pi,Nat.cast_prod,Real.log_prod (fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : axis I i = 1 := Finsupp.indicator_of_mem i.2 _
  simp [eq,Nat.card_eq_fintype_card,ZMod.card]

theorem cardinal (hx : Uniform X) (hy : Uniform Y) (eq : Setoid.ker X = Setoid.ker Y) :
    Nat.card A = Nat.card B := by
  rw [← Nat.card_congr (Setoid.quotientKerEquivOfSurjective X hx.surjective),
    ← Nat.card_congr (Setoid.quotientKerEquivOfSurjective Y hy.surjective),eq]

def frame (g : LocalPerm) (ξ : Vec) := (W).filtration (g • ofCoeffs ξ)

theorem frame_add (g : LocalPerm) (ξ η : Vec) :
    frame lim sym g (ξ+η) = frame lim sym g ξ ∔ frame lim sym g η := by
  unfold frame
  rw [← GaussianModel.smul_filtration,← GaussianModel.smul_filtration,
    ← GaussianModel.smul_filtration,(W).filtration_ofCoeffs_add,
    group_smul_coneAdd]

theorem frame_scale (g : LocalPerm) (c : ℝ≥0) (ξ : Vec) :
    frame lim sym g ((c:ℝ) • ξ) = c • frame lim sym g ξ := by
  unfold frame
  rw [← GaussianModel.smul_filtration,← GaussianModel.smul_filtration,← NNReal.smul_def,
    Frame.scale_coeff,smul_comm]

theorem frame_tail (g : LocalPerm) (ξ : Vec) (a : ℝ) :
    val ((frame lim sym g ξ).step a) =
      (ProbabilityTheory.gaussianReal 0 ⟨‖frame lim sym g ξ‖^2,sq_nonneg _⟩).real (Ici a) := by
  have q : (⟨‖frame lim sym g ξ‖^2,sq_nonneg _⟩ : ℝ≥0) =
      ⟨siteVariance ξ,siteVariance_nonneg⟩ := NNReal.eq (Edge.model_variance g ξ lim sym)
  rw [q]
  exact Edge.model_law g ξ lim sym a

def point (h : Uniform X) := (W).filtration (observe h)

theorem point_norm (h : Uniform X) : ‖point lim sym h‖^2 = Real.log (Nat.card A) := by
  obtain ⟨g,I,eq⟩ := h.exists_ker_eq_ker_smul
  rw [point,observe_block h eq,cardinal h ((uniform_pattern I).smul g) eq]
  exact (Edge.model_variance g (axis I) lim sym).trans (axis_val I)

end HeightGeometry.Observations
