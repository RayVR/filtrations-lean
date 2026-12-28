import RankWindow

/-!
# Bounds for a single step

The first layer contains the step. A shift down by
the full depth gives the reverse inclusion.
-/

noncomputable section
open ValuedModule Matrix MetricLattice ValuedLattice Set Gaussian Gaussian.ConvexLogVolume
  Discrete Discrete.PartitionProfile PlaceModule RankModule Filter Topology MeasureTheory
open scoped NNReal

namespace HeightGeometry.Windows
variable {O I R : Type} [CommRing O] [Fintype I] [Fintype R]

variable (J : ConvexLogVolume O) (p : Label)
local notation "B" => J.placeModule.ball
local notation "U" => J.lattice

theorem extend {t : ℝ≥0} (ht : 1 ≤ t) :
    U p ≤ B 0 Unit ⊔ U (t • p) := by
  obtain ⟨g,a,rfl⟩ := exists_frame p
  have mem : a ∈ segment ℝ 0 ((t:ℝ) • a) := by
    have h : 1 ≤ (t:ℝ) := ht
    have pos : (0:ℝ) < t := lt_of_lt_of_le zero_lt_one h
    refine ⟨1-(t:ℝ)⁻¹,(t:ℝ)⁻¹,sub_nonneg.mpr (inv_le_one_of_one_le₀ h),
      inv_nonneg.mpr pos.le,sub_add_cancel _ _,?_⟩
    rw [smul_zero,zero_add,inv_smul_smul₀ pos.ne']
  have h := J.inf_le_inf_sup_inf_of_mem_segment g a mem
  rw [inf_idem] at h
  have w : frame g 0 = (0,0) := frame_zero g 0
  rw [w,show (t:ℝ) • a = t • a from rfl,frame_smul] at h
  rw [J.ball_eq_lattice,Int.cast_zero,neg_zero]
  exact h.trans (sup_le_sup inf_le_right inf_le_right)

theorem below_step (n : ℕ) :
    B 0 Unit ⊓ (J.placeModule.twist n).app (U p) ≤ J.stepLattice p n := by
  refine ge_of_tendsto ((J.tendsto_layers p).apply_nhds n) ?_
  filter_upwards [eventually_ge_atTop (1:ℝ≥0)] with t ht
  have h := congrArg (fun z => (J.placeModule.twist n).app z)
      (sup_eq_right.mpr (extend J p ht))
  rw [Hom.app_sup] at h
  have k := sup_eq_right.mp h
  rw [Hom.app_sup,twist_ball,add_zero,J.twist_lattice n (t • p)] at k
  have lower : U ((t • p).1, (t • p).2 - (↑n : ℤ)) ≤ U (t • p) :=
    J.lattice_mono _ (sub_le_self _ (by positivity))
  change _ ≤ J.layers (t • p) n
  rw [show J.layers (t • p) n = B 0 Unit ⊓ (U (t • p) ⊔ B n Unit) by simp [layers,layer_eq]]
  exact inf_le_inf_left _ <| k.trans <| sup_le le_sup_right (lower.trans le_sup_left)

theorem above_step (n : ℕ) :
    J.stepLattice p n ≤ layer 0 n (U p) := by
  simpa only [one_smul,layers] using J.stepLattice_le p 1 n

end HeightGeometry.Windows
