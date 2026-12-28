import PositiveSteps

/-!
# No nonzero jump carries positive rank

The positive result also applies to the opposite profile. The
complement relation exchanges a negative level of one profile
with a positive level of its opposite. This leaves only zero.
-/

noncomputable section
open RealFiltration CatZeroCone CatZeroCone.Ultralimit MetricLattice
  Filter Topology Discrete Discrete.PartitionProfile ValuedModule
open scoped NNReal RealInnerProductSpace
open CompleteMetricLattice

namespace JetGeometry
variable {K : Type} [Field K] (G : GaussianModel K) (u : PartitionProfile)
local notation "f" => G.filtration u
local notation "X" => Symmetry.copy 0 • (G.filtration u)
local notation "Y" => Symmetry.copy 1 • (G.filtration u)

theorem profile_opposite : ∃ v, IsOpposite f (G.filtration v) := by
  obtain ⟨g,ξ,rfl⟩ := u.exists_eq
  refine ⟨g • ofCoeffs (-ξ),?_⟩
  rw [← G.smul_filtration,← G.smul_filtration]
  have h := isOpposite_map_neg (G.filtration <| ofCoeffs ·) G.filtration_ofCoeffs_add ξ
  rw [IsOpposite,← group_smul_coneAdd,h,group_smul_zero]

private theorem opposite_rank {L : Type*} [CompleteMetricLattice L] {x y : RealFiltration L}
    (opp : IsOpposite x y) (a : ℝ) :
    val (x.step a) + val (⨆ b ∈ Set.Ioi (-a), y.step b) = val (⊤ : L) := by
  let n : Splitting L := ⟨x,y,opp⟩
  have splits : n.Splits 0 := by simp [Splitting.Splits,CatZeroCone.Splits]
  have all : n.up.step a ⊔ n.below a = ⊤ := by
    simpa [step_zero] using splits.step_le_inf_sup_inf 0 a
  have h := val_sup_add_val_inf (n.up.step a) (n.below a)
  rw [all,(n.disjoint_step_below a).eq_bot,val_bot,add_zero] at h
  exact h.symm

theorem negative_step_right {a : ℝ} (ha : a < 0) :
    (⨆ b ∈ Set.Ioi a, (f).step b) = (f).step a := by
  obtain ⟨v,h⟩ := profile_opposite G u
  have l := opposite_rank h a
  have r := opposite_rank h.symm (-a)
  rw [neg_neg] at r
  rw [positive_step_right G v (neg_pos.mpr ha)] at l
  refine eq_of_le_of_val_le (iSup₂_le fun _ hb =>
    (f).antitone_step (Set.mem_Ioi.mp hb).le) ?_
  linarith only [l,r]

theorem rotation_continuous {a : ℝ} (ha : a ≠ 0) : ContinuousAt (f).step a := by
  rcases lt_or_gt_of_ne ha with h | h
  · refine continuousAt_iff_continuous_left'_right'.mpr
      ⟨(f).continuousWithinAt_step _,?_⟩
    have lim := (f).tendsto_step_nhdsGT a
    rw [negative_step_right G u h] at lim
    exact lim
  exact positive_step_continuous G u h

end JetGeometry
