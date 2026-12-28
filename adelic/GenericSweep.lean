import OppositeSpan

/-!
# The reference area over the field

The area of the common dimension equals the sum of two
Lovász extensions of the rank of one image. This statement
uses only the axioms of an adelic model.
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

def fieldSweep : ℝ := ∫ t, gen(t)

theorem rank_lipschitz :
    LipschitzWith 1 (fun T : A.M.Sub J => dim (T.map K(p))) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  simpa only [NNReal.coe_one,one_mul] using!
    (lipschitzWith_val.dist_le_mul (X.map K(p)) (Y.map K(p))).trans (by
      simpa only [NNReal.coe_one,one_mul] using RankModule.dist_map_le K(p) X Y)

include onto

theorem field_rank : gen(τ) =
    dim ((X(τ)).map K(p)) + dim ((Y(τ)).map K(p)) - Fintype.card I := by
  have u := val_sup_add_val_inf ((X(τ)).map K(p)) ((Y(τ)).map K(p))
  rw [generic_span A p g z onto] at u
  rw [eq_sub_iff_add_eq,add_comm]
  exact (congrArg (· + _) dim_top.symm).trans u

theorem field_integral :
    Integrable (fun t => gen(t)) ∧
    fieldSweep A p g z =
      lovasz (fun T : A.M.Sub J => dim (T.map K(p))) in₀(A,frames g z) +
      lovasz (fun T : A.M.Sub J => dim (T.map K(p))) in₀(A,frames g (-z)) := by
  let f (w : J → Vec) (t : ℝ) := dim ((hit(A,frames g w,t)).map K(p)) -
    dim (((0 : RealFiltration (A.M.Sub J)).step t).map K(p))
  have i (w : J → Vec) : Integrable (f w) :=
    RealFiltration.integrable_sub_of_lipschitzWith (χ := fun T : A.M.Sub J => dim (T.map K(p)))
      (C := 1) in₀(A,frames g w) (0 : RealFiltration (A.M.Sub J)) (rank_lipschitz A p)
  have sur : Function.Surjective (K(p)).mulVec :=
    Matrix.mulVec_surjective_map (algebraMap (𝓞 F) F) onto
  have e : (fun t => gen(t)) =ᵐ[volume] fun t => f z t + f (-z) (-t) := by
    have nz : ∀ᵐ t : ℝ, t ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [nz] with t ht
    dsimp only [f]
    rw [field_rank A p g z onto,Windows.rank_ref K(p) sur,Windows.rank_ref K(p) sur]
    rcases ht.lt_or_gt with l|r
    · rw [ite_eq_left l.le,ite_eq_right (not_le.mpr (neg_pos.mpr l))]
      ring
    rw [ite_eq_right r.not_ge,ite_eq_left (neg_nonpos.mpr r.le)]
    ring
  refine ⟨((i z).add (i (-z)).comp_neg).congr e.symm,?_⟩
  rw [fieldSweep,integral_congr_ae e,integral_add (i z) (i (-z)).comp_neg,integral_neg_eq_self]
  rfl

end HeightGeometry.Tower
