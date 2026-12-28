import SweepSlope

/-!
# A constant term can be read modulo any multiple of log d

Unit normalizations may change the slope. A residual that tends to
zero still determines the constant for any test with stable deficit.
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


theorem deep_moduli {D : ℕ → ℕ+} (big : Tendsto (fun k => orderAt (D k) v) atTop atTop) :
    Tendsto D atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [big.eventually (eventually_gt_atTop
      ((Finset.Iic b).sup fun l => orderAt l v))] with k hk
  exact le_of_not_gt fun lt => hk.not_ge (Finset.le_sup (f := fun l => orderAt l v)
    (Finset.mem_Iic.mpr lt.le))

theorem unique_intercept {D : ℕ → ℕ+} {x y : ℝ}
    (big : Tendsto D atTop atTop)
    (small : Tendsto (fun k => Real.log (D k)*x+y) atTop (𝓝 0)) : y = 0 := by
  have l := log_grows.comp big
  have e : x = 0 := by
    have t := (small.div_atTop l).sub (l.const_div_atTop y)
    rw [sub_zero] at t
    refine tendsto_nhds_unique tendsto_const_nhds (t.congr' ?_)
    filter_upwards [l.eventually (eventually_gt_atTop 0)] with k hk
    have h : 0 < Real.log (D k) := hk
    dsimp only [Function.comp_apply]
    field_simp
    ring
  simp only [e,mul_zero,zero_add] at small
  exact tendsto_nhds_unique tendsto_const_nhds small

end HeightGeometry.Tower
