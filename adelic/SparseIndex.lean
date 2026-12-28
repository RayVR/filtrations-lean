import CutIndex
import InactiveRows

/-!
# Preservation of the local loss

Every added coordinate has the score of the second input.
Before its cutoff, the two extra dimensions in the rank difference cancel.
After the cutoff, the extra rows have no effect.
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

variable {K : Type} [Fintype K] [DecidableEq K]
  (h : Matrix I K (𝓞 F)) (c : Matrix K J (𝓞 F)) (D E : Matrix K K (𝓞 F))
local notation "aux(" U "," b "," a "," t ")" =>
  (Sub.directSum ref(U,b,a,t) (RealFiltration.step (RealFiltration.const («L» := A.M.Sub K) b) t))

theorem sparseCut_index (de : D * E = 1) (ed : E * D = 1) (eq : -(h * E * c) = p)
    (k : ℕ) (a b t : ℝ) :
    (L).truncatedIndex (sparseCut h c D) aux(U,b,a,t) k =
      (L).truncatedIndex (cutMatrix p) ref(U,b,a,t) k := by
  by_cases r : k = 0
  · simp only [r,zero_length]
  let : NeZero k := ⟨r⟩
  have e {X Y : Type} [Fintype X] [Fintype Y] (S : A.M.Sub X) (T : A.M.Sub Y) :
      (r(k)).app (S.directSum T) = ((r(k)).app S).directSum ((r(k)).app T) :=
    (r(k)).isLax.map_directSum S T
  have de' : K(D) * K(E) = 1 := by
    unfold Matrix.mapAlgebraMap
    rw [← Matrix.map_mul,de]
    simp
  have ed' : K(E) * K(D) = 1 := by
    unfold Matrix.mapAlgebraMap
    rw [← Matrix.map_mul,ed]
    simp
  have eq' : -(K(h) * K(E) * K(c)) = K(p) := by
    rw [← eq]
    unfold Matrix.mapAlgebraMap
    rw [← Matrix.map_mul,← Matrix.map_mul]
    ext
    simp only [Matrix.map_apply,Matrix.neg_apply,map_neg]
  rw [length_image,length_image,sparseCut_base,cutMatrix_base,e,e,e]
  by_cases x : t ≤ b
  · simp only [RealFiltration.step_const,x,ite_true,Reduction.app_top]
    rw [sparseCut_top _ _ _ _ de' ed',eq',sparseCut_top _ _ _ _ de ed,eq]
    ring
  · simp only [RealFiltration.step_const,x,ite_false,Reduction.app_bot]
    rw [sparseCut_bot _ _ _ K(p),sparseCut_bot _ _ _ p]

theorem sparseCut_cap (de : D * E = 1) (ed : E * D = 1) (eq : -(h * E * c) = p)
    (a b t : ℝ) :
    cappedCost A (sparseCut h c D) d aux(U,b,a,t) =
      cappedCost A (cutMatrix p) d ref(U,b,a,t) := by
  unfold cappedCost
  simp only [sparseCut_index A _ p U h c D E de ed eq]

end HeightGeometry.Tower
