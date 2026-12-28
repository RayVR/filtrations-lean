import ModelSweep

/-!
# A quotient mean as a difference of two inner products

A linear map loses the part of each step in its
kernel. Integrate rank-nullity by the Lovász extension.
-/

noncomputable section
open MeasureTheory ValuedModule MetricLattice RankModule Matrix
open RealFiltration CatZeroCone
open scoped CatZeroCone RealInnerProductSpace

namespace HeightGeometry.Windows
variable {O I R : Type} [CommRing O] [Fintype I] [Fintype R]
  {M : RankModule O} (A : Matrix R I O)

def kernel (M : RankModule O) (A : Matrix R I O) : M.Sub I :=
  (⊤ : M.Sub I).infKer A

theorem inf_kernel (X : M.Sub I) : X ⊓ kernel M A = X.infKer A := by
  simp [Sub.ext_iff,kernel]

theorem loss (X : M.Sub I) :
    ⟪indicator X,indicator ⊤⟫ - ⟪indicator X,indicator (kernel M A)⟫ = dim (X.map A) := by
  rw [inner_indicator_indicator,inner_indicator_indicator,inf_top_eq,inf_kernel]
  exact sub_eq_of_eq_add (dim_map_add_dim_infKer A X).symm

theorem quotient_lovasz (X : RealFiltration (M.Sub I)) :
    X.mean - ⟪indicator (kernel M A),X⟫ = lovasz (fun S => dim (S.map A)) X := by
  rw [← inner_indicator_top,CatZeroCone.inner_comm _ X,CatZeroCone.inner_comm _ X,
    inner_sub_inner_eq_lovasz]
  simp only [loss]

theorem rank_ref (onto : Function.Surjective A.mulVec) (t : ℝ) :
    dim (((0 : RealFiltration (M.Sub I)).step t).map A) =
      if t ≤ 0 then (Fintype.card R : ℝ) else 0 := by
  classical
  rw [step_zero]
  obtain ⟨Q,hQ⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp onto
  split
  · rw [Sub.map_top_of_mul_eq_one hQ,dim_top]
  rw [← loss,inner_indicator_indicator,inner_indicator_indicator,bot_inf_eq,bot_inf_eq,sub_self]

theorem quotient_mean (onto : Function.Surjective A.mulVec) (X : RealFiltration (M.Sub I)) :
    X.mean - ⟪indicator (kernel M A),X⟫ =
      ∫ t, centered (Fintype.card R) (fun s => dim ((X.step s).map A)) t := by
  rw [quotient_lovasz,lovasz]
  simp only [rank_ref A onto,centered]

end HeightGeometry.Windows
