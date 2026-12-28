import CutMatrix
import SweepGain

/-!
# Restriction of the local index to a prescribed interval

Give the two auxiliary inputs constant scores. The
local index of the larger matrix is the original
index in the interval, and zero elsewhere.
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
variable [DecidableEq I] [DecidableEq J] {a b : ℝ}
local notation "ref(" U "," c "," d "," t ")" =>
  (Sub.directSum (Sub.directSum U (RealFiltration.step (RealFiltration.const («L» := A.M.Sub J) c) t))
    (RealFiltration.step (RealFiltration.const («L» := A.M.Sub I) d) t))

theorem cutMatrix_index (k : ℕ) (a b t : ℝ) :
    (L).truncatedIndex (cutMatrix p) ref(U,b,a,t) k =
      if a < t ∧ t ≤ b then (L).truncatedIndex p U k else 0 := by
  by_cases h : k = 0
  · simp only [h,zero_length,ite_self]
  let : NeZero k := ⟨h⟩
  have e {X Y : Type} [Fintype X] [Fintype Y] (S : A.M.Sub X) (T : A.M.Sub Y) :
      (r(k)).app (S.directSum T) = ((r(k)).app S).directSum ((r(k)).app T) :=
    (r(k)).isLax.map_directSum S T
  rw [length_image,cutMatrix_base,e,e,cutMatrix_dim,cutMatrix_dim,length_image,
    RealFiltration.step_const,RealFiltration.step_const]
  by_cases x : t ≤ b <;> by_cases y : t ≤ a <;>
    simp [x,y,lt_iff_not_ge,Reduction.dim_app,dim_bot]

theorem cutMatrix_cap (a b t : ℝ) :
    cappedCost A (cutMatrix p) d ref(U,b,a,t) =
      if a < t ∧ t ≤ b then cappedCost A p d U else 0 := by
  unfold cappedCost
  simp only [cutMatrix_index]
  split <;> simp_all

end HeightGeometry.Tower
