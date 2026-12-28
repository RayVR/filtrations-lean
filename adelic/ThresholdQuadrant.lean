import SignedThresholds

/-!
# The missing length in a rectangle of thresholds

The first scale moves the positive thresholds. The second moves
the negative thresholds. Outside the positive quadrant set the
loss to zero.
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

def signedLoss (x y : ℝ) :=
  if 0 < x ∧ 0 < y then full - R(A,m,x,y) else 0

local notation "F₀" => (signedLoss A p d m)

theorem signed_bounds (x y : ℝ) : 0 ≤ F₀ x y ∧ F₀ x y ≤ full := by
  have log : 0 ≤ Real.log d := Real.log_nonneg (Nat.one_le_cast.mpr (PNat.pos d))
  unfold signedLoss
  split
  · obtain ⟨a,b⟩ := modular_bounds A p d (Sub.box columns(A,m,x,y))
    exact ⟨sub_nonneg.mpr (b.trans (mul_le_mul_of_nonneg_left
      ((dim_mono le_top).trans_eq dim_top) log)),sub_le_self _ a⟩
  exact ⟨le_rfl,by positivity⟩

theorem signed_quadrant : Quadrant.OnQuadrant F₀ full where
  measurable := by
    have e : MeasurableSet {r : ℝ × ℝ | 0 < r.1 ∧ 0 < r.2} :=
      (measurableSet_Ioi (a := (0:ℝ))).prod (measurableSet_Ioi (a := (0:ℝ)))
    exact Measurable.ite e (measurable_const.sub (measured_table A p d m)) measurable_const
  range := signed_bounds A p d m
  vanishes x y h := ite_eq_right (not_and_or.mpr (h.imp not_lt.mpr not_lt.mpr))
  left x y hx := by
    by_cases hy : 0 < y
    · rw [signedLoss,ite_eq_left ⟨hx,hy⟩]
      apply ((row_tends A p d m x y).const_sub full).congr'
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hx)] with z hz
      simp [signedLoss,hz,hy]
    simp [signedLoss,hy]
  right x y hy := by
    by_cases hx : 0 < x
    · rw [signedLoss,ite_eq_left ⟨hx,hy⟩]
      apply ((column_tends A p d m x y).const_sub full).congr'
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hy)] with z hz
      simp [signedLoss,hz,hx]
    change Tendsto (fun z => signedLoss A p d m x z) _ _
    simp [signedLoss,hx]

theorem unit_corner :
    F₀ 1 1 = full - modularRank A p d (markedBox A m) := by
  simp [signedLoss,markedBox]

end HeightGeometry.Tower
