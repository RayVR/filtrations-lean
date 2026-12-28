import UnshiftedLimits
import Intercepts

/-!
# Separate scales for positive and negative thresholds

A closed step varies continuously from the left. Multiplication by
a negative threshold changes this to continuity from the right.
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

open Discrete Discrete.PartitionProfile Gaussian
local notation "Vec" => ((Site →₀ ℝ) × ℝ)
local notation "full" => (Real.log d * Fintype.card I)
local notation "hit(" A "," s "," t ")" =>
  (RealFiltration.step (Windows.input (AdelicModel.toGaussianModel A) s) t)
variable (B : AdelicModel F) (m : J → Mark)

local notation "τ(" t "," x "," y ")" =>
  (ite (0 < (t:ℝ)) (x*t) (y*t))
local notation "columns(" A "," m "," x "," y ")" =>
  (fun j => mark A (Prod.fst (m j),τ((Prod.snd (m j)),x,y)))
local notation "R(" A "," m "," x "," y ")" =>
  (modularRank A p d (Sub.box columns(A,m,x,y)))

theorem row_decreases (y : ℝ) : Antitone (fun x => R(A,m,x,y)) := by
  intro x z le
  apply modular_mono
  apply Sub.box_mono
  intro j
  apply RealFiltration.antitone_step
  dsimp only
  split
  · exact mul_le_mul_of_nonneg_right le (by positivity)
  exact le_rfl

theorem column_increases (x : ℝ) : Monotone (fun y => R(A,m,x,y)) := by
  intro y z le
  apply modular_mono
  apply Sub.box_mono
  intro j
  apply RealFiltration.antitone_step
  dsimp only
  split
  · exact le_rfl
  exact mul_le_mul_of_nonpos_right le (le_of_not_gt ‹¬ 0 < (m j).2›)

theorem row_tends (x y : ℝ) :
    Tendsto (fun z => R(A,m,z,y)) (𝓝[<] x) (𝓝 R(A,m,x,y)) := by
  refine (modular_lipschitz A p d).continuous.continuousAt.tendsto.comp
    (continuous_box.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun j => ?_))
  by_cases e : 0 < (m j).2
  · simp only [ite_eq_left e,mark]
    apply RealFiltration.continuousWithinAt_step _ (x*(m j).2) |>.tendsto.comp
    rw [tendsto_nhdsWithin_iff]
    exact ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _,
      Eventually.mono self_mem_nhdsWithin fun z hz => mul_lt_mul_of_pos_right hz e⟩
  simp only [ite_eq_right e]
  exact tendsto_const_nhds

theorem column_tends (x y : ℝ) :
    Tendsto (fun z => R(A,m,x,z)) (𝓝[>] y) (𝓝 R(A,m,x,y)) := by
  refine (modular_lipschitz A p d).continuous.continuousAt.tendsto.comp
    (continuous_box.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun j => ?_))
  rcases lt_trichotomy 0 (m j).2 with e|e|e
  · simp only [ite_eq_left e]
    exact tendsto_const_nhds
  · simp [← e]
  simp only [ite_eq_right (not_lt.mpr e.le),mark]
  apply RealFiltration.continuousWithinAt_step _ (y*(m j).2) |>.tendsto.comp
  rw [tendsto_nhdsWithin_iff]
  exact ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _,
    Eventually.mono self_mem_nhdsWithin fun z hz => mul_lt_mul_of_neg_right hz e⟩

theorem measured_table :
    Measurable fun r : ℝ × ℝ => R(A,m,r.1,r.2) :=
  Scales.joint_decreasing (fun x y => R(A,m,x,y))
    (fun x => (column_increases A p d m x).measurable)
    (row_decreases A p d m) (row_tends A p d m)

end HeightGeometry.Tower
