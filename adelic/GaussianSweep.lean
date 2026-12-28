import SweepSlope
import VolumeSpectrum
import RealizedPrices
import GaussianCuts

/-!
# The field coefficient in the Gaussian construction

All frames give the sum of two opposite log volumes.
In a common frame, that sum is the Gaussian mean of the
integral of the common column dimension.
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
open Gaussian.RankFamily
variable {μ : (RankFamily F → ℝ) →ₗ[ℝ] ℝ} (h : Slopes.Admissible μ)
  {η : (Slopes.family h).model.Definable → ℝ}
  (hη : Prices.Allowed (Slopes.family h).localLattices η)
local notation "T₀" => (gaussianMeanSlope (And.left h) (And.left (And.right h)))
local notation "A₀" => (Prices.realize (Slopes.family h) hη)

include onto

theorem field_price :
    lovasz (fun T : (A₀).M.Sub J => dim (T.map K(p))) in₀(A₀,s) = (T₀).vol K(p) s := by
  have sur : Function.Surjective (K(p)).mulVec :=
    Matrix.mulVec_surjective_map (algebraMap (𝓞 F) F) onto
  rw [← Windows.quotient_lovasz]
  exact (Windows.model_quotient K(p) s h.1 h.2.1 sur).symm

theorem gaussian_area :
    fieldSweep A₀ p g z =
      (T₀).vol K(p) (frames g z) + (T₀).vol K(p) (frames g (-z)) := by
  rw [(field_integral A₀ p g z onto).2,field_price p _ onto h hη,field_price p _ onto h hη]

theorem mean_area (g₀ : LocalPerm) :
    fieldSweep A₀ p (fun _ => g₀) z =
      ∫ ω, (∫ t, Bases.width F (Columns.col K(p)) (fun i => SiteLaw.score ω (z i)) t)
        ∂SiteLaw.law := by
  have sur : Function.Surjective (K(p)).mulVec :=
    Matrix.mulVec_surjective_map (algebraMap (𝓞 F) F) onto
  rw [gaussian_area p _ z onto h hη]
  exact SiteLaw.opposite_cuts g₀ h.1 h.2.1 (fun i => i.rank) (fun _ _ => rfl) sur z

theorem mean_slope (g₀ : LocalPerm) :
    Tendsto (fun k : ℕ+ => arithmeticSweep A₀ p k (fun _ => g₀) z / Real.log k)
      atTop (𝓝 (∫ ω, (∫ t, Bases.width F (Columns.col K(p)) (fun i => SiteLaw.score ω (z i)) t)
        ∂SiteLaw.law)) := by
  rw [← mean_area p z onto h hη g₀]
  exact sweep_slope A₀ p _ z onto

end HeightGeometry.Tower
