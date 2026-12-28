import BorderRank
import IdentitySweep

/-!
# Multiplication of a modulus and a block of columns

For the matrix [d p, I] at modulus c d the two extra terms
from the identity columns combine to give an identity sweep.
Its integral is zero. The remaining sweep is [p, I] at c.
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
variable [DecidableEq I] (c : ℕ+) (f : J ⊕ I → LocalPerm) (u : J ⊕ I → Vec)
local notation "bdr(" p ")" => (Matrix.fromCols p (1 : Matrix I I (𝓞 F)))
local notation "cut₀(" p "," d "," t ")" =>
  (cutValue A p p d hit(A,frames f u,t) hit(A,frames f (-u),(-t)))
local notation "i(" t ")" => hit(A,frames (f ∘ Sum.inr) (u ∘ Sum.inr),t)
local notation "j(" t ")" => hit(A,frames (f ∘ Sum.inr) (-(u ∘ Sum.inr)),(-t))

omit [DecidableEq I] in
theorem split_columns (t : ℝ) :
    hit(A,frames f u,t) =
      (hit(A,frames (f ∘ Sum.inl) (u ∘ Sum.inl),t)).directSum i(t) := by
  rw [column_labels,markedBox,Sub.box_sum]
  rfl

theorem border_cut (t : ℝ) :
    cut₀(bdr(δ • p),(c*d),t) = cut₀(bdr(p),c,t) + Real.log d * dim (i(t) ⊓ j(t)) := by
  have e : K((1 : Matrix I I (𝓞 F))) = 1 := by simp [Matrix.mapAlgebraMap]
  have q := field_rank A (1 : Matrix I I (𝓞 F)) (f ∘ Sum.inr) (u ∘ Sum.inr)
    (fun x => ⟨x,Matrix.one_mulVec x⟩) t
  rw [e,Sub.map_one,Sub.map_one] at q
  rw [cut_identity,cut_identity,combined_full A _ _ f u (bordered_mulVec_surjective _),
    combined_full A _ _ f u (bordered_mulVec_surjective _),split_columns,split_columns,
    border_rank,border_rank,log_mul,q]
  rw [show (-u) ∘ Sum.inr = -(u ∘ Sum.inr : I → Vec) from rfl]
  ring

theorem border_sweep :
    arithmeticSweep A bdr(δ • p) (c*d) f u = arithmeticSweep A bdr(p) c f u := by
  obtain ⟨i,_⟩ := field_integral A (1 : Matrix I I (𝓞 F)) (f ∘ Sum.inr) (u ∘ Sum.inr)
    (fun x => ⟨x,Matrix.one_mulVec x⟩)
  have k := identity_zero A (f ∘ Sum.inr) (u ∘ Sum.inr)
  have a : K((1 : Matrix I I (𝓞 F))) = 1 := by simp [Matrix.mapAlgebraMap]
  unfold fieldSweep at k
  simp only [a,Sub.map_one] at i k
  unfold arithmeticSweep
  simp_rw [border_cut]
  rw [integral_add (cut_integrable A _ _ _ _ _) (i.const_mul _),integral_const_mul,
    k,mul_zero,add_zero]

end HeightGeometry.Tower
