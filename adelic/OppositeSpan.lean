import OppositeResidues

/-!
# Opposite sweeps span at every depth

Assume the integral matrix has an integral right inverse.
A joint image that fills the first residue space fills
all the quotients. Thus the two ranks add with a fixed
correction. The common rank increases with the depth.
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
include onto

theorem opposite_span :
    (((r(n)).app X(τ)).map p) ⊔ (((r(n)).app Y(τ)).map p) = ⊤ := by
  rw [← reduced_sum]
  apply onto_higher
  rw [reduced_sum,residue_onto A v p g z onto]

theorem generic_span :
    (X(τ)).map K(p) ⊔ (Y(τ)).map K(p) = ⊤ := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (HeightOneSpectrum (𝓞 F)))
  let R := (A.lattices w).reduction 1
  have h : (R.app X(τ)).map p ≤ R.app ((X(τ)).map K(p)) := R.map_app_le p _
  have e : (R.app Y(τ)).map p ≤ R.app ((Y(τ)).map K(p)) := R.map_app_le p _
  have up := R.subspaceHom.monotone' (show (X(τ)).map K(p) ≤
    (X(τ)).map K(p) ⊔ (Y(τ)).map K(p) from le_sup_left)
  have down := R.subspaceHom.monotone' (show (Y(τ)).map K(p) ≤
    (X(τ)).map K(p) ⊔ (Y(τ)).map K(p) from le_sup_right)
  have all := sup_le (h.trans up) (e.trans down)
  dsimp only [R] at all
  rw [opposite_span A w p g z onto] at all
  change (⊤ : (adicQuotient (𝓞 F) (A.lattices w).place 1).Sub I) ≤
    R.app ((X(τ)).map K(p) ⊔ (Y(τ)).map K(p)) at all
  have b := dim_mono all
  rw [Reduction.dim_app,dim_top] at b
  exact MetricLattice.eq_of_le_of_val_le le_top (dim_top.trans_le b)

theorem joint_rank :
    dim ((((r(n)).app X(τ)).map p) ⊓ (((r(n)).app Y(τ)).map p)) =
      dim (((r(n)).app X(τ)).map p) + dim (((r(n)).app Y(τ)).map p) - Fintype.card I := by
  have h := val_sup_add_val_inf (((r(n)).app X(τ)).map p) (((r(n)).app Y(τ)).map p)
  rw [opposite_span A v p g z onto] at h
  rw [eq_sub_iff_add_eq,add_comm]
  exact (congrArg (· + _) dim_top.symm).trans h

theorem joint_grows {m : ℕ} [NeZero m] (le : n ≤ m) :
    dim ((((r(n)).app X(τ)).map p) ⊓ (((r(n)).app Y(τ)).map p)) ≤
      dim ((((r(m)).app X(τ)).map p) ⊓ (((r(m)).app Y(τ)).map p)) := by
  rw [joint_rank A v p g z onto,joint_rank A v p g z onto]
  exact sub_le_sub (add_le_add (image_grows L p _ le) (image_grows L p _ le)) le_rfl

end HeightGeometry.Tower
