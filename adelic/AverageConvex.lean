import AverageVolume

/-!
# Convexity and equivariance after integration

The map on profile coordinates is linear in each frame.
It commutes with the full symmetry monoid and with dilation.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix Filter Topology
  Discrete Discrete.PartitionProfile Gaussian MeasureTheory ProbabilityTheory
open scoped NNReal House

namespace HeightGeometry.Scales
variable {O : Type} [CommRing O] {I J : Type} [Fintype I] [Fintype J]
  (J₀ : ConvexLogVolume O) (p : Matrix I J O) (s : J → Label)
  {ρ : ProbabilityMeasure ℝ≥0}
  (small : ∀ᵐ v ∂(ρ : Measure ℝ≥0), v ≤ 1)
  {L : (ℝ≥0 → ℝ) →ₗ[ℝ] ℝ}
  (avg : ∀ f : ℝ≥0 → ℝ, Integrable f ρ → L f = ∫ v, f v ∂ρ)
local notation "V" => ((Site →₀ ℝ) × ℝ)

omit [Fintype J] in
theorem path_symmetry (g : Symmetry) (v : ℝ≥0) : path (g • s) v = g • path s v := by
  funext j
  exact Prod.ext (smul_comm g (NNReal.sqrt v) (s j).1).symm rfl

omit [Fintype J] in
theorem path_dilate (c v : ℝ≥0) : path (c • s) v = c • path s v := by
  funext j
  exact Prod.ext (smul_comm _ _ _) rfl

omit [Fintype J] in
theorem line_add (x y : J → V) (a b t : ℝ) :
    line (a • x + b • y) t = a • line x t + b • line y t := by
  funext j
  apply Prod.ext
  · change t • (a • (x j).1 + b • (y j).1) = a • t • (x j).1 + b • t • (y j).1
    rw [smul_add,smul_comm t a,smul_comm t b]
  rfl

def averageConvex (small : ∀ᵐ v ∂(ρ : Measure ℝ≥0), v ≤ 1)
    (avg : ∀ f : ℝ≥0 → ℝ, Integrable f ρ → L f = ∫ v, f v ∂ρ) : ConvexLogVolume O where
  toLogVolume := averageVolume J₀ small avg
  one := by
    intro J _ _ x
    rw [averaged _ _ _ small avg (fun y => ⟨y,Matrix.one_mulVec y⟩)]
    simp only [J₀.one,path,Function.comp_apply,changeScale,integral_const,probReal_univ,one_smul]
  invariant := by
    intro g _ _ _ _ p onto x
    rw [averaged _ _ _ small avg onto,averaged _ _ _ small avg onto]
    exact integral_congr_ae (Eventually.of_forall fun v => by
      dsimp only
      rw [path_symmetry,J₀.invariant g onto])
  convexOn := by
    intro I J _ _ p onto g
    refine ⟨convex_univ,fun x _ y _ a b ha hb e => ?_⟩
    dsimp only
    simp only [averaged J₀ p _ small avg onto,smul_eq_mul]
    rw [← integral_const_mul,← integral_const_mul,← integral_add
      ((volume_integrable J₀ _ _ small onto).const_mul _)
      ((volume_integrable J₀ _ _ small onto).const_mul _)]
    refine integral_mono (volume_integrable J₀ _ _ small onto)
      (((volume_integrable J₀ _ _ small onto).const_mul _).add
        ((volume_integrable J₀ _ _ small onto).const_mul _)) fun v => ?_
    simp only [path_frames,line_add]
    exact (J₀.convexOn onto g).2 (Set.mem_univ _) (Set.mem_univ _) ha hb e

end HeightGeometry.Scales
