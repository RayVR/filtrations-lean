import RotatedSteps
import ComparisonGeometry

/-!
# Different complements for one binary filtration

Let a and b be independent bits. The change b ↦ b + a
fixes the positive profile of a and the joint profile.
If it also fixed the opposite profile of a, subtraction
in the original coefficient system would recover the
same information point for b and b + a.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Discrete.PartitionProfile Filter Topology
  ValuedModule RankModule RealFiltration Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] (X : FiltrationCone F)
open EntropyCone

local notation "I₀" => ({(2,0)} : Finset Site)
local notation "I₁" => ({(2,1)} : Finset Site)

private theorem mixed_bits (X : FiltrationCone F) :
    ∃ g : LocalPerm, g • pattern I₀ = pattern I₀ ∧
      g • point X (PartitionProfile.block (-1) I₀) ≠ point X (PartitionProfile.block (-1) I₀) := by
  let e : Pattern I₀ ≃ Pattern I₁ := Fintype.equivOfCardEq (by simp)
  let a := pattern I₀
  let b := pattern I₁
  have ha : Uniform a := uniform_pattern _
  have hb : Uniform b := uniform_pattern _
  have independent : Independent b a := independent_pattern (by simp)
  obtain ⟨hu,hi⟩ := hb.add_comp_and_independent independent e
  obtain ⟨g,hb',ha'⟩ := (independent.uniform_pair hb ha).exists_smul_eq_and
    (hi.uniform_pair hu ha)
  refine ⟨g,ha',fun fixed => ?_⟩
  have other : Independent (b + e ∘ a) b := by
    have h := ((ha.comp_equiv e).add_comp_and_independent
      (independent.symm.comp_left e) id).2
    rw [add_comm]
    exact h
  have diff : info X (b + e ∘ a) ≠ info X b := by
    intro same
    have zero := other.inner_eq_zero (X := X) dependsOnVar_info dependsOnVar_info
    rw [same,CatZeroCone.inner_self,hb.norm_info_sq] at zero
    have pos : 1 < (Nat.card (Pattern I₁) : ℝ) := by simp
    exact (Real.log_pos pos).ne zero.symm
  have undo : info X b ∔ info X a ∔ point X (PartitionProfile.block (-1) I₀) = info X b := by
    unfold a b
    rw [info_pattern,info_pattern,block_neg,← point_add,← point_add,add_neg_cancel_right]
  have move := congrArg (g • ·) undo
  rw [group_smul_coneAdd,group_smul_coneAdd,smul_info g hb.dependsOnFinite,
    smul_info g ha.dependsOnFinite,ha',hb',fixed,info_add_comp_coneAdd_info hb independent e,
    undo] at move
  exact diff move.symm

local notation "B" => (X.filtration (PartitionProfile.block 1 I₀))

/-- The binary profile admits two distinct opposite profiles. -/
theorem binary_opposites :
    ∃ u v : PartitionProfile, IsOpposite B (X.filtration u) ∧
      IsOpposite B (X.filtration v) ∧ X.filtration u ≠ X.filtration v := by
  obtain ⟨g,ha,ne⟩ := mixed_bits X
  let u := PartitionProfile.block (-1) I₀
  have h : IsOpposite B (X.filtration u) := by
    unfold u
    rw [block_neg]
    exact isOpposite_map_neg (X.filtration <| ofCoeffs ·) X.filtration_ofCoeffs_add _
  refine ⟨u,g • u,h,?_,?_⟩
  · have moved := congrArg (g • ·) h
    rw [group_smul_coneAdd,X.smul_filtration,smul_block_one ha,
      X.smul_filtration,group_smul_zero] at moved
    exact moved
  intro eq
  apply ne
  rw [smul_point]
  exact congrArg (ofConst (hyperfilter ℕ)) eq.symm

theorem step_complement {v u : PartitionProfile}
    (h : IsOpposite (X.filtration v) (X.filtration u)) {a : ℝ} (ha : a ≠ 0) :
    IsCompl ((X.filtration v).step (-a)) ((X.filtration u).step a) := by
  let p : Splitting (X.M.Sub Unit) := ⟨X.filtration v,X.filtration u,h⟩
  have eq : p.below (-a) = (X.filtration u).step a := by
    change (⨆ b ∈ Set.Ioi (- -a), (X.filtration u).step b) = _
    rw [neg_neg]
    rcases lt_or_gt_of_ne ha with h | h
    · exact negative_step_right X.toGaussianModel u h
    exact positive_step_right X.toGaussianModel u h
  have splits : p.Splits 0 := by simp [Splitting.Splits,CatZeroCone.Splits]
  rw [← eq]
  refine ⟨p.disjoint_step_below _,codisjoint_iff_le_sup.mpr ?_⟩
  simpa [step_zero,p] using splits.step_le_inf_sup_inf 0 (-a)

/-- A step of the normalized binary profile has two distinct
complements among the original Gaussian steps. -/
theorem binary_complements :
    ∃ (a : ℝ) (u v : PartitionProfile), a ≠ 0 ∧
      IsOpposite B (X.filtration u) ∧ IsOpposite B (X.filtration v) ∧
      IsCompl ((B).step (-a)) ((X.filtration u).step a) ∧
      IsCompl ((B).step (-a)) ((X.filtration v).step a) ∧
      (X.filtration u).step a ≠ (X.filtration v).step a := by
  obtain ⟨u,v,left,right,ne⟩ := binary_opposites X
  have diff : ∃ a : ℝ, a ≠ 0 ∧ (X.filtration u).step a ≠ (X.filtration v).step a := by
    by_contra! same
    apply ne
    refine RealFiltration.ext fun a => ?_
    by_cases ha : a = 0
    · subst a
      exact tendsto_nhds_unique (X.filtration u |>.continuousWithinAt_step 0)
        ((X.filtration v |>.continuousWithinAt_step 0).congr'
          (eventually_mem_nhdsWithin.mono fun r hr => (same r (ne_of_lt hr)).symm))
    exact same a ha
  obtain ⟨a,ha,h⟩ := diff
  exact ⟨a,u,v,ha,left,right,step_complement X left ha,
    step_complement X right ha,h⟩

end JetGeometry
