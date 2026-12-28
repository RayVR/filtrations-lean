import CopyIntersection
import PencilDimension

/-!
# A pencil with positive width on a positive step

The step where the two complements differ might be at a
negative level. In that case the horizontal space lies
at a positive level. A cut that meets this horizontal space
also detects the difference of the complements.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Discrete.PartitionProfile Filter Topology
  ValuedModule RankModule RealFiltration Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] (X : FiltrationCone F)
open MetricLattice CompleteMetricLattice
local notation "L" => (GaussianModel.action X.toGaussianModel (Symmetry.copy 0))
local notation "R" => (GaussianModel.action X.toGaussianModel (Symmetry.copy 1))
local notation "F₀(" w "," b ")" => (RealFiltration.step (GaussianModel.filtration X.toGaussianModel w) b)
local notation "parts(" S "," P "," Q ")" => (S ⊓ P ⊔ S ⊓ Q)

theorem positive_section :
    ∃ (A C D : X.M.Sub Unit) (w : PartitionProfile) (b : ℝ),
      IsDefinableFrom X.steps A ∧ IsDefinableFrom X.steps C ∧ IsDefinableFrom X.steps D ∧
      IsCompl A D ∧ IsCompl A C ∧ 0 < b ∧
      ¬ (R).app C ⊓ (L).app F₀(w,b) ≤ (R).app D := by
  obtain ⟨a,u,v,ha,_,_,g,h,ne⟩ := binary_complements X
  let z := PartitionProfile.block 1 {(2,0)}
  let A := F₀(z,-a)
  let C := F₀(u,a)
  let D := F₀(v,a)
  have mem (x : PartitionProfile) (c : ℝ) : IsDefinableFrom X.steps F₀(x,c) :=
    .of_mem ⟨(x,c),rfl⟩
  have width : dim (C ⊓ D) < dim C := sub_pos.mp (interval_width h g ne)
  rcases lt_or_gt_of_ne ha with neg | pos
  · let H := A ⊓ (C ⊔ D)
    have large : dim (⊥ : X.M.Sub Unit) < dim H := by
      have rank : dim H + dim (C ⊓ D) = dim C := (pencil_dimensions h g).1
      rw [dim_bot]
      linarith only [width,rank]
    have pos := neg_pos.mpr neg
    obtain ⟨w,hit⟩ := copy_intersection X pos (show H ≤ F₀(z,-a) from inf_le_left) large
    refine ⟨A,C,D,w,-a,mem _ _,mem _ _,mem _ _,h,g,pos,fun bad => hit ?_⟩
    obtain ⟨t,opp⟩ := profile_opposite X.toGaussianModel w
    obtain ⟨sep,parts⟩ := copy_split X _ _ X.inner_copy_filtration opp pos
    have sub : ((R).app C ⊔ (R).app D) ⊓ (L).app F₀(w,-a) ≤ (R).app D := by
      rw [split_join sep (parts C) (parts D)]
      exact sup_le bad inf_le_left
    have base : A ⊓ D = ⊥ := h.inf_eq_bot
    rw [← base,Hom.app_inf,Hom.app_inf,Hom.app_sup,inf_assoc]
    exact inf_le_inf le_rfl sub
  obtain ⟨w,hit⟩ := copy_intersection X pos (show C ≤ F₀(u,a) from le_rfl) width
  refine ⟨A,C,D,w,a,mem _ _,mem _ _,mem _ _,h,g,pos,fun bad => hit ?_⟩
  rw [Hom.app_inf]
  exact le_inf inf_le_left bad

end JetGeometry
