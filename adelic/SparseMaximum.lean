import SparseRestriction
import GainWindow

/-!
# Recovery of one local window from a test of width three

The coefficient set can be fixed before the prime, the precision
and the model are specified. The same modulus gives the maximum
for all models over the field.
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

variable {S : Set (𝓞 F)}

theorem sparse_maximum (hs : 1 ∈ S) (gen : AddSubgroup.closure S = ⊤) (le : t ≤ 0) :
    ∃ (K R : Type) (_ : Fintype K) (_ : Fintype R) (Q : Matrix R K (𝓞 F))
      (g : K → LocalPerm) (z : K → Vec) (d : ℕ+),
      Function.Surjective Q.mulVec ∧ RowWidth S 3 Q ∧
      ∀ B : AdelicModel F,
        0 ≤ placeWindow B v p s n t ∧
        sweepGain B Q g z d d = placeWindow B v p s n t ∧
        totalGain B Q g z = ENNReal.ofReal (placeWindow B v p s n t) := by
  obtain ⟨q,d,e⟩ := window_integral v p s (n := n) le
  obtain ⟨K,R,_,_,Q,h,u,o,w,_,eq⟩ := sparse_restriction q (Windows.twice I s 0 0) hs gen le
  refine ⟨K,R,inferInstance,inferInstance,Q,h,u,d,o,w,fun B => ?_⟩
  exact gain_attained B _ d h u o (fun k => (eq B _).trans (e B k))

end HeightGeometry.Tower
