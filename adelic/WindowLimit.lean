import WindowBounds
import BallTails

/-!
# Removing the restriction on the input

The increment lies between two ranks. For the large
ball, the number of conditions tends to zero.
-/

noncomputable section
open ValuedModule Matrix MetricLattice ValuedLattice Set Gaussian Gaussian.ConvexLogVolume
  Discrete Discrete.PartitionProfile PlaceModule RankModule Filter Topology MeasureTheory
open scoped NNReal

namespace HeightGeometry.Windows
variable {O I R : Type} [CommRing O] [Fintype I] [Fintype R]
  {P : PlaceModule O} (A : Matrix R I O)
variable (J : GaussianLogVolume O) (p : I → Label)
local notation "B" => J.placeModule.ball
local notation "D" => domain J.toConvexLogVolume p

theorem input_limit :
    Tendsto (restricted J.toConvexLogVolume p) atTop (𝓝 D) :=
  continuous_box.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun i => meet_ball J (p i))

theorem unit_bounds :
    cutRank J A p ≤ change J.placeModule A D 0 ∧
      change J.placeModule A D 0 ≤ cutRank J A ((1:ℝ) +ᵥ p) :=
  ⟨unit_lower A J p,le_of_tendsto' ((continuous_change A J.placeModule 0).continuousAt.tendsto.comp
    (input_limit J p)) (unit_upper_restricted A J p)⟩

theorem large_ball :
    Tendsto (fun m : ℕ => (D).conditions A (B (-m) R)) atTop (𝓝 0) := by
  let S := restricted J.toConvexLogVolume p
  have h : Tendsto (fun m => val D - val (S m)) atTop (𝓝 0) := by
    simpa only [sub_self] using!
      tendsto_const_nhds (x := val D) |>.sub (continuous_val.continuousAt.tendsto.comp
        (input_limit J p))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun m => sub_nonneg.mpr (val_mono (Sub.mapSup_le_iff.mp le_rfl).2)) ?_
  intro m
  have le : S m ≤ D := Sub.box_mono fun _ => inf_le_left
  have sm : S m ≤ B (-m) I := by
    rw [ball_eq_box]
    exact Sub.box_mono fun _ => inf_le_right
  have k : A ∈ (S m).hom (B (-m) R) := by
    apply Sub.hom_mono sm le_rfl
    rw [ball_eq_box (ι := I),ball_eq_box (ι := R)]
    exact Sub.mem_pow_hom_pow _ _
  have z : (S m).mapSup A (B (-m) R) = B (-m) R :=
    le_antisymm (Sub.mapSup_le_iff.mpr ⟨k,le_rfl⟩) (Sub.mapSup_le_iff.mp le_rfl).2
  have w := (Sub.conditions_sub_mem_Icc (u := A) («D» := B (-m) R) le).2
  simpa only [Sub.conditions,z,sub_self,sub_zero] using w

end HeightGeometry.Windows
