import KernelValue

/-!
# Stability under changes of all the input filtrations

The distance between the two indicator filtrations
is the square root of the output rank. The four-point
inequality gives the same constant for the log volume.
-/

noncomputable section
open MeasureTheory ValuedModule MetricLattice RankModule Matrix
open RealFiltration CatZeroCone
open scoped CatZeroCone RealInnerProductSpace

namespace HeightGeometry.Windows
variable {O I R : Type} [CommRing O] [Fintype I] [Fintype R]
  {M : RankModule O} (A : Matrix R I O)

theorem kernel_dist (onto : Function.Surjective A.mulVec) :
    dist (indicator (⊤ : M.Sub I)) (indicator (kernel M A)) = Real.sqrt (Fintype.card R) := by
  classical
  obtain ⟨Q,hQ⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp onto
  have e := dim_map_add_dim_infKer (M := M) A ⊤
  rw [Sub.map_top_of_mul_eq_one hQ,dim_top] at e
  rw [dist_indicator_indicator,MetricLattice.dist_eq,top_sup_eq,top_inf_eq]
  exact congrArg Real.sqrt (sub_eq_of_eq_add e.symm)

end HeightGeometry.Windows

open MeasureTheory Filter Discrete Discrete.PartitionProfile ValuedModule
  Gaussian Gaussian.RankFamily RankModule Matrix MetricLattice Topology
open scoped NNReal

namespace HeightGeometry.Windows
variable {I R K : Type} [Fintype I] [Fintype R] [Field K]
  (A : Matrix R I K) (p : I → Label)
  {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ}
  (lim : (smallScaleFilter K).IsGeneralizedLimit μ)
  (sym : ∀ c : UnitPair, ∀ f, (smallScaleFilter K).BoundedAtFilter f →
    μ (f ∘ RankFamily.rotate c) = μ f)
local notation "W" => gaussianMeanSlope lim sym

variable (q : I → Label)
theorem log_variation (onto : Function.Surjective A.mulVec) :
    (W).vol A p - (W).vol A q ≤ Real.sqrt (Fintype.card R) *
      dist (input (W).model p) (input (W).model q) := by
  have e := inner_sub_sub_add_le_dist_mul_dist
    (indicator (⊤ : (W).model.M.Sub I)) (indicator (kernel (W).model.M A))
    (input (W).model p) (input (W).model q)
  rw [kernel_dist A onto,inner_indicator_top,inner_indicator_top] at e
  rw [model_quotient A p lim sym onto,model_quotient A q lim sym onto]
  linarith only [e]

theorem log_lipschitz (onto : Function.Surjective A.mulVec) :
    |(W).vol A p - (W).vol A q| ≤ Real.sqrt (Fintype.card R) *
      dist (input (W).model p) (input (W).model q) := by
  rw [abs_sub_le_iff]
  exact ⟨log_variation A p lim sym q onto,
    by rw [dist_comm]; exact log_variation A q lim sym p onto⟩

end HeightGeometry.Windows
