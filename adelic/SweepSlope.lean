import CutLoss

/-!
# The leading coefficient of the arithmetic sweep

Along all integers tending to infinity, the normalized
common length tends to the common dimension over the field.
An integral right inverse gives domination by that same
dimension. No restriction on the prime factors is needed.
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
variable (x : RealFiltration (A.M.Sub J)) (y : RealFiltration (A.M.Sub H))
  (g : J → LocalPerm) (z : J → Vec)
local notation "in₀(" A "," w ")" => (Windows.input (AdelicModel.toGaussianModel A) w)
variable (s : J → Label) {t : ℝ}
local notation "hit(" A "," s "," t ")" =>
  (RealFiltration.step (in₀(A,s)) t)
local notation "full" => (Real.log d * Fintype.card I)
variable {n : ℕ} [NeZero n]
local notation "X(" t ")" => hit(A,frames g z,t)
local notation "Y(" t ")" => hit(A,frames g (-z),(-t))
variable (onto : Function.Surjective p.mulVec) (τ : ℝ)
local notation "gen(" t ")" => (dim (Sub.map K(p) X(t) ⊓ Sub.map K(p) Y(t)))
local notation "score(" d "," t ")" => (cutValue A p p d X(t) Y(t))

theorem log_grows : Tendsto (fun k : ℕ+ => Real.log k) atTop atTop :=
  Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop)

include onto

theorem cut_slope :
    Tendsto (fun k : ℕ+ => score(k,τ) / Real.log k) atTop (𝓝 gen(τ)) := by
  let C := cost A p X(τ) + cost A p Y(τ)
  have l := (tendsto_const_nhds (x := gen(τ))).sub (log_grows.const_div_atTop C)
  rw [sub_zero] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l tendsto_const_nhds ?_ ?_
  · filter_upwards [log_grows.eventually (eventually_gt_atTop 0)] with k pos
    have h : (0:ℝ) < Real.log k := pos
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ h]
    have r : Real.log k * gen(τ) - score(k,τ) ≤ C :=
      (cut_between A p k g z onto τ).2
    linarith only [r]
  filter_upwards [log_grows.eventually (eventually_gt_atTop 0)] with k pos
  exact (div_le_iff₀' pos).mpr (sub_nonneg.mp (cut_between A p k g z onto τ).1)

theorem sweep_slope :
    Tendsto (fun k : ℕ+ => arithmeticSweep A p k g z / Real.log k) atTop
      (𝓝 (fieldSweep A p g z)) := by
  have h : Tendsto (fun k : ℕ+ => ∫ t, score(k,t) / Real.log k)
      atTop (𝓝 (fieldSweep A p g z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => gen(t)) ?_ ?_
      (field_integral A p g z onto).1 (Eventually.of_forall (cut_slope A p g z onto))
    · exact Eventually.of_forall fun k =>
        ((cut_integrable A p p k in₀(A,frames g z) in₀(A,frames g (-z))).div_const _).aestronglyMeasurable
    filter_upwards [log_grows.eventually (eventually_gt_atTop 0)] with k pos
    have u : (0:ℝ) < Real.log k := pos
    filter_upwards with t
    rw [Real.norm_of_nonneg (div_nonneg (cut_bounds A p p k _ _).1 u.le)]
    exact (div_le_iff₀' u).mpr (sub_nonneg.mp (cut_between A p k g z onto t).1)
  simpa only [integral_div,arithmeticSweep] using h

end HeightGeometry.Tower
