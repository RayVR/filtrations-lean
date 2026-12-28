import KernelMean

/-!
# Log volume is a kernel measurement in the model

The total mean is the sum of the shifts. The
kernel removes exactly its pairing with the input.
-/

noncomputable section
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

open RealFiltration CatZeroCone
open scoped CatZeroCone RealInnerProductSpace

def input (G : GaussianModel K) (p : I → Label) : RealFiltration (G.M.Sub I) :=
  RankModule.Filtration.box (fun i => (G.filtration (p i).1).shift (p i).2)

theorem rank_input (G : GaussianModel K) (t : ℝ) :
    dim (((input G p).step t).map A) = modelRank G A p t := rfl

theorem model_quotient (onto : Function.Surjective A.mulVec) :
    (W).vol A p =
      (input (W).model p).mean - ⟪indicator (kernel (W).model.M A),input (W).model p⟫ := by
  rw [quotient_mean A onto,← (model_coarea A p lim sym onto).2]
  rfl

theorem indicator_square {L : Type*} [CompleteMetricLattice L] (Z : L) :
    ‖indicator Z‖ ^ 2 = val Z := by
  have h := inner_indicator_indicator Z Z
  rw [CatZeroCone.inner_def,dist_self,inf_idem] at h
  linarith only [h]

theorem model_distances (onto : Function.Surjective A.mulVec) :
    2*(W).vol A p =
      dist (input (W).model p) (indicator (kernel (W).model.M A)) ^ 2 -
      dist (input (W).model p) (indicator ⊤) ^ 2 + Fintype.card R := by
  classical
  obtain ⟨Q,hQ⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp onto
  have hk := dim_map_add_dim_infKer (M := (W).model.M) A ⊤
  rw [Sub.map_top_of_mul_eq_one hQ,dim_top] at hk
  change (Fintype.card R : ℝ) + val (kernel (W).model.M A) =
    val (⊤ : (W).model.M.Sub I) at hk
  rw [model_quotient A p lim sym onto,← inner_indicator_top,
    CatZeroCone.inner_comm _ (input (W).model p),CatZeroCone.inner_comm _ (input (W).model p),
    CatZeroCone.inner_def,CatZeroCone.inner_def,indicator_square,indicator_square]
  linarith only [hk]

theorem input_mean :
    (input (W).model p).mean = ∑ i, (p i).2 := by
  classical
  have eq := (model_coarea (1 : Matrix I I K) p lim sym (fun y => ⟨y,Matrix.one_mulVec y⟩)).2
  rw [Gaussian.ConvexLogVolume.one] at eq
  have h := quotient_mean (1 : Matrix I I K) (fun y => ⟨y,Matrix.one_mulVec y⟩) (input (W).model p)
  rw [← eq,← show (input (W).model p).mean - ⟪indicator (kernel (W).model.M 1),
    input (W).model p⟫ = ∫ t, centered (Fintype.card I) (modelRank (W).model 1 p) t from h]
  have z : kernel (W).model.M (1 : Matrix I I K) = ⊥ := by
    simp [kernel,Sub.ext_iff]
  rw [z,inner_indicator_bot,sub_zero]

theorem kernel_value (onto : Function.Surjective A.mulVec) :
    (W).vol A p = ∑ i, (p i).2 -
      ⟪indicator (kernel (W).model.M A),input (W).model p⟫ := by
  rw [model_quotient A p lim sym onto,input_mean]

end HeightGeometry.Windows
