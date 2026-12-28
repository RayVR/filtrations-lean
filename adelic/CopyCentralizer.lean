import CopyIntervals

/-!
# A change in one copy fixes the other copy

A step of a profile in the second copy splits the entire
first copy. Intersect that step with a complementary pair.
This reverses the roles of the step and the pair. Density
extends the result from profile steps to all subspaces.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Discrete.PartitionProfile Filter Topology
  ValuedModule RankModule RealFiltration Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] (X : FiltrationCone F)

local notation "L" => (GaussianModel.action X.toGaussianModel (Symmetry.copy 0))
local notation "R" => (GaussianModel.action X.toGaussianModel (Symmetry.copy 1))

open CompleteMetricLattice

theorem copy_complement_fixed {A D : X.M.Sub Unit} (h : IsCompl A D)
    (t : F) (ht : t ≠ 0) (S : X.M.Sub Unit) :
    (splitScale (copied_complement X (Symmetry.copy 0) h) t ht).app ((R).app S) =
      (R).app S := by
  let φ := splitScale (copied_complement X (Symmetry.copy 0) h) t ht
  refine fix_copy_of_steps X (Symmetry.copy 1) φ ?_ S
  intro u
  let Z := fun a => (R).app ((X.filtration u).step a)
  have eq (a : ℝ) (ne : a ≠ 0) : φ.app (Z a) = Z a := by
    obtain ⟨v,opp⟩ := profile_opposite X.toGaussianModel u
    have c := step_complement X opp.symm ne
    have pair := copied_complement X (Symmetry.copy 1) c
    have rev (T : X.M.Sub Unit) :=
      split_of_double pair (fixed_opposite X (Symmetry.copy 1) (Symmetry.copy 0)
        (fun p q => by rw [CatZeroCone.inner_comm,X.inner_copy_filtration])
        ne opp.symm c 2 (by norm_num) T)
    have split (T : X.M.Sub Unit) := (rev T).trans (sup_comm _ _)
    have law := split_join pair.symm (split A) (split D)
    rw [(copied_complement X (Symmetry.copy 0) h).sup_eq_top,top_inf_eq,
      inf_comm ((L).app A),inf_comm ((L).app D)] at law
    exact splitScale_graded _ ht law.le
  intro a
  by_cases nz : a = 0
  · subst a
    have lim : Tendsto Z (𝓝[<] 0) (𝓝 (Z 0)) :=
      (R).continuous_app.continuousAt.tendsto.comp ((X.filtration u).continuousWithinAt_step 0)
    exact tendsto_nhds_unique (φ.continuous_app.continuousAt.tendsto.comp lim)
      (lim.congr' (eventually_mem_nhdsWithin.mono fun r hr => (eq r (ne_of_lt hr)).symm))
  exact eq a nz

omit [NumberField F] in
theorem enlarge_first {M : RankModule F} {A C E G : M.Sub Unit}
    (sep : IsCompl E G) (h : IsCompl A C) (inc : C ≤ E) : IsCompl (A ⊓ E ⊔ G) C := by
  have eq : A ⊓ E ⊔ C = E := by
    rw [sup_comm,← sup_inf_assoc_of_le _ inc,sup_comm,h.sup_eq_top,top_inf_eq]
  constructor
  · rw [disjoint_iff]
    have left : (A ⊓ E ⊔ G) ⊓ E = A ⊓ E := by
      rw [sup_inf_assoc_of_le _ inf_le_right,sep.symm.inf_eq_bot,sup_bot_eq]
    rw [← inf_eq_right.mpr inc,← inf_assoc,left,inf_right_comm,h.inf_eq_bot,bot_inf_eq]
  rw [codisjoint_iff,sup_right_comm,eq,sep.sup_eq_top]

end JetGeometry
