import RowJoins
import RankWindow

/-!
# Approximation from both directions by balls

Translation in a single frame reduces the two
tails of each lattice to one Laplace bound.
-/

noncomputable section
open ValuedModule Matrix MetricLattice ValuedLattice Set Gaussian Gaussian.ConvexLogVolume
  Discrete Discrete.PartitionProfile PlaceModule RankModule Filter Topology MeasureTheory
open scoped NNReal

namespace HeightGeometry.Windows
variable {O I R : Type} [CommRing O] [Fintype I] [Fintype R]
variable (J : GaussianLogVolume O)
local notation "B" => J.placeModule.ball
local notation "U" => J.lattice
local notation "V" => ((Site →₀ ℝ) × ℝ)

theorem join_tail (g : LocalPerm) (a b : V) :
    val (U (frame g a) ⊔ U (frame g b)) - val (U (frame g b)) ≤ laplace (a-b) := by
  let L := J.toConvexLogVolume
  have e := (Joins.frame_joins L g).pair_translate a b (-b)
  have z : frame g 0 = (0,0) := frame_zero g 0
  simp only [Function.comp_apply,add_neg_cancel,z,LinearMap.snd_apply,Prod.snd_neg] at e
  have t := J.val_lattice_sup_ball (frame g (a-b)) 0
  rw [J.ball_eq_lattice,Int.cast_zero,neg_zero] at t
  rw [J.val_lattice]
  change _ - b.2 ≤ _
  rw [sub_eq_add_neg,← e,← sub_eq_add_neg]
  rw [t]
  exact J.pairLogVolume_zero_le g (a-b)

theorem ball_coord (g : LocalPerm) (m : ℤ) :
    B m Unit = U (frame g (0,-(m:ℝ))) := by rw [frame_zero,J.ball_eq_lattice]

theorem tail_limit (C : ℝ) :
    Tendsto (fun m : ℕ => Real.exp (-(m:ℝ)+C)) atTop (𝓝 0) := by
  exact Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right atTop C
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))

theorem meet_ball (p : Label) :
    Tendsto (fun m : ℕ => U p ⊓ B (-m) Unit) atTop (𝓝 (U p)) := by
  obtain ⟨g,a,rfl⟩ := exists_frame p
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tail_limit (a.2+siteVariance a.1/2)) (fun m => dist_nonneg) ?_
  intro m
  dsimp only
  rw [MetricLattice.dist_eq,sup_eq_right.mpr inf_le_left,inf_eq_left.mpr inf_le_left]
  let D := B (-m) Unit
  have e := val_sup_add_val_inf (U (frame g a)) D
  rw [show val (U (frame g a)) - val (U (frame g a) ⊓ D) =
    val (U (frame g a) ⊔ D) - val D by linarith only [e]]
  unfold D
  rw [ball_coord J g]
  apply (join_tail J g _ _).trans
  simp only [laplace,Prod.fst_sub,Prod.snd_sub,sub_zero,Int.cast_neg,Int.cast_natCast,neg_neg]
  exact le_of_eq (congrArg Real.exp (by ring))

theorem sup_ball (p : Label) :
    Tendsto (fun m : ℕ => U p ⊔ B m Unit) atTop (𝓝 (U p)) := by
  obtain ⟨g,a,rfl⟩ := exists_frame p
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tail_limit (-a.2+siteVariance (-a.1)/2)) (fun m => dist_nonneg) ?_
  intro m
  dsimp only
  rw [MetricLattice.dist_eq,sup_eq_left.mpr le_sup_left,inf_eq_right.mpr le_sup_left,
    sup_comm,ball_coord J g]
  apply (join_tail J g _ _).trans
  simp only [laplace,Prod.fst_sub,Prod.snd_sub,zero_sub,Int.cast_natCast]
  exact le_of_eq (congrArg Real.exp (by ring))

end HeightGeometry.Windows
