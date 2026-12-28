import PairReduction
import SweepDeficit

/-!
# Two compatible columns have no local loss

The forward pair and the reverse pair may use
different common frames.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set
open scoped NNReal
namespace HeightGeometry.Tower
open Gaussian Discrete Discrete.PartitionProfile AdelicModel Branch MeasureTheory
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : HeightOneSpectrum (𝓞 F)) (d : ℕ+) {n : ℕ} [NeZero n]
local notation "L" => (LocalLattices.toIntegralStructure (A.lattices v))
local notation "R" => (reduction L n)
local notation "st(" u "," t ")" => (RealFiltration.step (GaussianModel.filtration (AdelicModel.toGaussianModel A) (ofCoeffs u)) t)
local notation "T" => (Unit ⊕ Unit)
local notation "Vec" => ((Site →₀ ℝ) × ℝ)
local notation "row(" O ")" => (Matrix.of fun (_ : Unit) (_ : T) => (1:O))
local notation "s₀(" g "," ξ ")" => (frame g (ξ,0))
local notation "cut(" s "," t ")" => (RealFiltration.step (Windows.input (AdelicModel.toGaussianModel A) s) t)

theorem zero_pair (f : LocalPerm) (ξ ζ : Site →₀ ℝ) (t : ℝ) :
    cappedCost A row(𝓞 F) d cut(pairOf s₀(f,ξ) s₀(f,ζ),t) = 0 := by
  let e := Symmetry.ofLocalPerm f
  have shift (u : Site →₀ ℝ) :
      mark A ((s₀(f,u)).1,t-(s₀(f,u)).2) = (A.action e).app st(u,t) := by
    change (A.filtration (f • ofCoeffs u)).step (t-0) = _
    rw [sub_zero]
    exact congrArg (fun x : A.M.Filtration => x.step t) (A.filtration_smul e (ofCoeffs u))
  have h : cut(pairOf s₀(f,ξ) s₀(f,ζ),t) = (A.action e).app
      ((st(ξ,t)).directSum st(ζ,t)) := by
    rw [column_labels,markedBox,Sub.box_sum,Sub.box_unit,Sub.box_unit,
      (A.action e).isLax.map_directSum]
    exact congrArg₂ Sub.directSum (shift ξ) (shift ζ)
  rw [h,cappedCost]
  refine (tsum_congr ?_).trans tsum_zero
  intro w
  rw [A.lattices.truncatedIndex_app]
  by_cases j : orderAt d w = 0
  · rw [j,zero_length,mul_zero]
  let : NeZero (orderAt d w) := ⟨j⟩
  rw [unshifted_index,mul_zero]

variable (g : T → LocalPerm) (z : T → Vec)
  {f u : LocalPerm} {ξ ζ ξ' ζ' : Site →₀ ℝ}
  (fw : frames g z = pairOf s₀(f,ξ) s₀(f,ζ))
  (bw : frames g (-z) = pairOf s₀(u,ξ') s₀(u,ζ'))

include fw bw in
theorem compatible_pair :
    arithmeticSweep A row(𝓞 F) d g z = Real.log d * fieldSweep A row(𝓞 F) g z := by
  have h := (deficit_integral A row(𝓞 F) d g z sum_onto).2
  have t (a : ℝ) := cut_loss A row(𝓞 F) d g z sum_onto a
  simp only [t] at h
  simp only [fw,bw,zero_pair,add_zero,integral_zero] at h
  exact (sub_eq_zero.mp h).symm

open Gaussian.RankFamily
variable {μ : (RankFamily F → ℝ) →ₗ[ℝ] ℝ} (h : Slopes.Admissible μ)
  {η : (Slopes.family h).model.Definable → ℝ}
  (hη : Prices.Allowed (Slopes.family h).localLattices η)
local notation "T₀" => (gaussianMeanSlope (And.left h) (And.left (And.right h)))
local notation "A₀" => (Prices.realize (Slopes.family h) hη)

include fw bw in
theorem pair_formula :
    arithmeticSweep A₀ row(𝓞 F) d g z = Real.log d *
      (Real.sqrt (siteVariance (ξ-ζ)/(2*Real.pi)) +
        Real.sqrt (siteVariance (ξ'-ζ')/(2*Real.pi))) := by
  rw [compatible_pair A₀ d g z fw bw,gaussian_area _ _ _ sum_onto h hη,fw,bw]
  have e : (row(𝓞 F)).mapAlgebraMap F = row(F) := by ext; simp [Matrix.mapAlgebraMap]
  rw [e,Branch.pair_value,Branch.pair_value]

end HeightGeometry.Tower
