import TriangleMatrix
import BorderSweep

/-!
# The three copies contribute equal ranks before and after reduction

The two auxiliary outputs give a copy of U ⊕ U.
It contributes no index at any prime or precision.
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
variable [DecidableEq I] [DecidableEq J] (V₀ : A.M.Sub I)
local notation "row₂" => (Matrix.fromCols ((2 : 𝓞 F) • p) (1 : Matrix I I (𝓞 F)))
local notation "X₀" => (Sub.directSum U V₀)
local notation "X₃" => (Sub.directSum (Sub.directSum (Sub.directSum U U) U) V₀)

theorem triangle_index (k : ℕ) :
    (L).truncatedIndex (triangle p) X₃ k = (L).truncatedIndex row₂ X₀ k := by
  by_cases e : k = 0
  · rw [e,zero_length,zero_length]
  let : NeZero k := ⟨e⟩
  have r {B C : Type} [Fintype B] [Fintype C] (X : A.M.Sub B) (Y : A.M.Sub C) :
      (r(k)).app (X.directSum Y) = ((r(k)).app X).directSum ((r(k)).app Y) :=
    (r(k)).isLax.map_directSum _ _
  have f : K(row₂) = ((2:F) • K(p)).fromCols (1 : Matrix I I F) := by
    unfold Matrix.mapAlgebraMap
    rw [fromCols_map]
    congr 1
    simp
  rw [length_image,length_image,triangle_base,f,r,r,r,r,triangle_rank,triangle_rank,
    ← r U U,Reduction.dim_app,add_sub_add_left_eq_sub]

theorem triangle_cap :
    cappedCost A (triangle p) d X₃ = cappedCost A row₂ d X₀ := by
  unfold cappedCost
  simp only [triangle_index]

end HeightGeometry.Tower
