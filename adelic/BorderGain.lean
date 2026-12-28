import BorderSweep
import SweepGeometry

/-!
# A sweep as the gain of another system

At modulus d the scaled system has zero sweep. At d² it
gives the sweep of the original system at d. Thus a finite
diagonal gain can read a finite sweep without a limit.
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
local notation "at(" p "," d "," t ")" =>
  (cutValue A p p d hit(A,frames f u,t) hit(A,frames f (-u),(-t)))
local notation "i(" t ")" => hit(A,frames (f ∘ Sum.inr) (u ∘ Sum.inr),t)
local notation "j(" t ")" => hit(A,frames (f ∘ Sum.inr) (-(u ∘ Sum.inr)),(-t))

omit [DecidableEq I] in
theorem sweep_one : arithmeticSweep A p 1 g z = 0 := by
  have zero (S : A.M.Sub J) (T : A.M.Sub J) : cutValue A p p 1 S T = 0 := by
    have b := cut_bounds A p p 1 S T
    apply le_antisymm _ b.1
    exact (b.2.trans (modular_bounds A p 1 S).2).trans (by simp)
  simp only [arithmeticSweep,zero,integral_zero]

theorem border_gain :
    sweepGain A bdr(δ • p) f u d d = arithmeticSweep A bdr(p) d f u := by
  have b := border_sweep A p d 1 f u
  rw [one_mul,sweep_one] at b
  rw [sweepGain,border_sweep,b,sub_zero,sub_zero]

variable {A} {B : AdelicModel F}

theorem border_gains_iff_geometry :
    (∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
      (p : Matrix I J (𝓞 F)) (d : ℕ+) (f : J ⊕ I → LocalPerm) (u : J ⊕ I → Vec),
      sweepGain A (((d:𝓞 F) • p).fromCols 1) f u d d =
        sweepGain B (((d:𝓞 F) • p).fromCols 1) f u d d) ↔
    ∃! m : A.M.Hom B.M, PreservesMarks A B m ∧ SamePairings A B m := by
  constructor
  · intro h
    apply place_sweeps_iff_geometry.mp
    intro w
    refine ⟨denominator,grow_at w,?_⟩
    intro I J _ _ _ P₀ g z
    apply tendsto_const_nhds.congr
    intro k
    rw [← border_gain,← border_gain,h,sub_self]
  intro h I J _ _ _ P₀ d₀ g z
  rw [border_gain,border_gain,sweeps_iff_geometry.mpr h]

end HeightGeometry.Tower
