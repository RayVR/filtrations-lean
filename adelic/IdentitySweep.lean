import SweepGain

/-!
# Identity columns have zero sweep

A column and its reverse have opposite means, including
the shifts. Addition of dimensions on products gives the
same statement for the whole list of columns.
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

theorem list_mean (w : J → A.M.Filtration) :
    (Filtration.box w).mean = ∑ j, (w j).mean := by
  have i (j) (_ : j ∈ Finset.univ) :=
    RealFiltration.integrable_sub_of_lipschitzWith (w j) 0 lipschitzWith_val
  rw [← sub_zero (Filtration.box w).mean,← mean_zero («L» := A.M.Sub J),
    mean_sub_mean_eq_integral]
  have k (j) : (w j).mean = ∫ t, val ((w j).step t) -
      val ((0 : A.M.Filtration).step t) := by
    rw [← mean_sub_mean_eq_integral,mean_zero,sub_zero]
  simp_rw [k]
  rw [← integral_finsetSum _ i]
  apply integral_congr_ae
  filter_upwards with t
  rw [Finset.sum_sub_distrib]
  change dim (Sub.box (fun j => (w j).step t)) - dim ((0 : RealFiltration (A.M.Sub J)).step t) = _
  rw [dim_box]
  simp only [step_zero]
  split <;> simp [dim_bot,dim_top]

theorem mean_opposite (f : LocalPerm) (x : Vec) :
    ((A.filtration (frame f x).1).shift (frame f x).2).mean +
      ((A.filtration (frame f (-x)).1).shift (frame f (-x)).2).mean = 0 := by
  have e : A.filtration (f • ofCoeffs x.1) ∔ A.filtration (f • ofCoeffs (-x.1)) = 0 := by
    rw [← GaussianModel.smul_filtration,← GaussianModel.smul_filtration,
      ← group_smul_coneAdd,← A.filtration_ofCoeffs_add,add_neg_cancel,ofCoeffs_zero,
      A.filtration_zero,group_smul_zero]
  rw [mean_shift,mean_shift]
  change (A.filtration (f • ofCoeffs x.1)).mean + x.2 * _ +
    ((A.filtration (f • ofCoeffs (-x.1))).mean + -x.2 * _) = 0
  have h := congrArg RealFiltration.mean e
  rw [mean_coneAdd,mean_zero] at h
  linarith only [h]

theorem identity_zero [DecidableEq J] :
    fieldSweep A (1 : Matrix J J (𝓞 F)) g z = 0 := by
  have e : K((1 : Matrix J J (𝓞 F))) = 1 := by simp [Matrix.mapAlgebraMap]
  rw [(field_integral A 1 g z (fun x => ⟨x,Matrix.one_mulVec x⟩)).2,e]
  simp only [Sub.map_one]
  change (in₀(A,frames g z)).mean + (in₀(A,frames g (-z))).mean = 0
  rw [Windows.input,Windows.input,list_mean,list_mean,← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ => mean_opposite A (g j) (z j)

end HeightGeometry.Tower
