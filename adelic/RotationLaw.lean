import New.Model.Gaussian.Model.Rotation

/-!
# Ranks of the steps under rotations

The filtration of a profile has mean zero. The step rank of a sum
of two scaled copies is the rank at the Euclidean rescaling of the
same profile. No probability law for its jumps is assumed.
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

theorem rotation_radius (s t : ℝ≥0) :
    ∃ r : ℝ≥0, (r : ℝ)^2 = (s : ℝ)^2 + (t : ℝ)^2 ∧
      ∃ g : Symmetry, s • X ∔ t • Y = g • (r • f) := by
  obtain ⟨a,h,k⟩ := UnitPair.exists_mul_sqrt_eq (s^2) (t^2)
  refine ⟨NNReal.sqrt (s^2+t^2),?_,Symmetry.rotation a,?_⟩
  · rw [← NNReal.coe_pow,NNReal.sq_sqrt,NNReal.coe_add,NNReal.coe_pow,NNReal.coe_pow]
  have eq := (G.isSelfSimilar_ray u).rotation_smul a (NNReal.sqrt (s^2+t^2))
  rw [h,k,NNReal.sqrt_sq,NNReal.sqrt_sq,smul_comm (Symmetry.copy 0) s,
    smul_comm (Symmetry.copy 1) t] at eq
  exact eq.symm

theorem symmetry_rank (g : Symmetry) (y : G.M.Filtration) (a : ℝ) :
    val ((g • y).step a) = val (y.step a) :=
  (G.action g).subspaceHom.val_map _

theorem rotation_mean : (f).mean = 0 := by
  obtain ⟨r,sq,g,eq⟩ := rotation_radius G u 1 1
  have same (k : Symmetry) (x : G.M.Filtration) : (k • x).mean = x.mean :=
    mean_map (G.action k).subspaceHom x
  have m := congrArg RealFiltration.mean eq
  rw [one_smul,one_smul,mean_coneAdd,same,same,same,mean_smul] at m
  rw [NNReal.coe_one] at sq
  have ne : (r : ℝ) ≠ 2 := fun h => by nlinarith only [sq,h]
  exact (mul_eq_zero.mp (show ((r : ℝ) - 2) * (f).mean = 0 by linarith only [m])).resolve_left
    (sub_ne_zero.mpr ne)

theorem step_rank_tendsto_zero {L : Type*} [CompleteMetricLattice L] (x : RealFiltration L) :
    Tendsto (fun a : ℝ => val (x.step a)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun r hr => Eventually.of_forall fun a =>
    hr.trans_le (val_nonneg _),fun r hr => ?_⟩
  filter_upwards [eventually_gt_atTop (relVal x 0 / r + 1)] with a ha
  have lt : relVal x 0 < r * (a - 1) := (div_lt_iff₀' hr).mp (by linarith)
  have pos : 1 < a := by linarith [div_nonneg (relVal_nonneg x 0) hr.le]
  have h := x.relVal_step_mul_le 0 pos.le
  rw [step_zero,ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0),relVal,inf_bot_eq,val_bot,sub_zero] at h
  exact lt_of_mul_lt_mul_right (h.trans_lt lt) (sub_nonneg.mpr pos.le)

end JetGeometry
