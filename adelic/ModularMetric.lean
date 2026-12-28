import ModularCut

/-!
# Metric bounds for the sum of the local image lengths

The coefficient log d is exact for the identity.
It is independent of the matrix and the number of columns.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : HeightOneSpectrum (𝓞 F))
local notation "W" => (⊤ : A.M.Sub Unit)
local notation "L" => (LocalLattices.toIntegralStructure (A.lattices v))
local notation "P" => (LocalLattices.place (A.lattices v))
local notation "d(" a ")" => (a • (1 : Matrix Unit Unit (𝓞 F)))

variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
  (p : Matrix I J (𝓞 F)) (q : Matrix I H (𝓞 F)) (d : ℕ+)
  (U : A.M.Sub J) (V : A.M.Sub H)
open AdelicModel Tensor MeasureTheory
open scoped House
local notation "K(" p ")" => (Matrix.mapAlgebraMap F p)
local notation "r(" k ")" => (reduction L k)
local notation "δ" => (d:𝓞 F)
local notation "Mark" => (Discrete.PartitionProfile × ℝ)

theorem total_weight :
    ∑ w ∈ (divisor δ).support, w.normalizedLogNorm * (orderAt d w:ℝ) = Real.log d := by
  simpa only [order_eq,NNReal.coe_natCast] using!
    (show ∑ w ∈ (divisor δ).support, w.normalizedLogNorm * (divisor δ w:ℝ) =
      Real.log d by
        simpa using (normalizedLogAbsNorm_eq_sum_of_subset (u := δ)
          (s := (divisor δ).support) Finset.Subset.rfl).symm)

theorem modular_bot : modularRank A p d ⊥ = 0 := by
  refine Finset.sum_eq_zero fun w _ => ?_
  unfold imageLength
  split <;> simp [dim_bot]

theorem modular_id [DecidableEq J] :
    modularRank A (1 : Matrix J J (𝓞 F)) d U = Real.log d * dim U := by
  rw [modularRank,← total_weight (F := F) d,Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold imageLength
  split
  · rename_i e
    simp [e]
  simp only [Sub.map_one,Reduction.dim_app,mul_assoc]

theorem modular_mono : Monotone (modularRank A p d) := by
  intro X Y h
  refine Finset.sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left ?_ w.normalizedLogNorm_pos.le
  unfold imageLength
  split
  · exact le_rfl
  rename_i e
  let : NeZero (orderAt d w) := ⟨e⟩
  exact mul_le_mul_of_nonneg_left
    (dim_mono (Sub.map_mono p (((A.lattices w).reduction _).subspaceHom.monotone' h)))
    (Nat.cast_nonneg _)

theorem modular_dist (X Y : A.M.Sub J) :
    dist (modularRank A p d X) (modularRank A p d Y) ≤ Real.log d * dist X Y := by
  rw [← total_weight (F := F) d,Finset.sum_mul]
  apply dist_sum_sum_le_of_le
  intro w _
  have pos := w.normalizedLogNorm_pos.le
  unfold imageLength
  split
  · simp only [mul_zero,dist_self]
    exact mul_nonneg (mul_nonneg pos (Nat.cast_nonneg _)) dist_nonneg
  rename_i e
  let : NeZero (orderAt d w) := ⟨e⟩
  let r := (A.lattices w).reduction (orderAt d w)
  have t : dist (dim ((r.app X).map p)) (dim ((r.app Y).map p)) ≤ dist X Y :=
    (MetricLattice.lipschitzWith_val.dist_le_mul _ _).trans (by
      simpa only [NNReal.coe_one,one_mul] using!
        (RankModule.dist_map_le p (r.app X) (r.app Y)).trans (r.dist_app_le X Y))
  rw [Real.dist_eq] at t
  rw [Real.dist_eq,← mul_sub,← mul_sub,abs_mul,abs_of_nonneg pos,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (orderAt d w)),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _)) pos

theorem modular_lipschitz : LipschitzWith (Real.log d).toNNReal (modularRank A p d) :=
  .of_dist_le_mul fun X Y => (modular_dist A p d X Y).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)

end HeightGeometry.Tower
