import TriangleIndex
import BorderGain

/-!
# The gain of a triangle

Repeat the first group of columns three times with identical
labels. Two new rows per column replace multiplication by two.
The gain from moduli two and four is the original sweep at two.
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
variable [DecidableEq I] [DecidableEq J] (c : ℕ+)
  (f : J ⊕ I → LocalPerm) (u : J ⊕ I → Vec)
local notation "row₂" => (Matrix.fromCols ((2 : 𝓞 F) • p) (1 : Matrix I I (𝓞 F)))

def threeCopies {α : Type} (x : J ⊕ I → α) : ((J ⊕ J) ⊕ J) ⊕ I → α :=
  let a := x ∘ Sum.inl
  Sum.elim (Sum.elim (Sum.elim a a) a) (x ∘ Sum.inr)

theorem three_cap (t : ℝ) :
    cappedCost A (triangle p) d hit(A,frames (threeCopies f) (threeCopies u),t) =
      cappedCost A row₂ d hit(A,frames f u,t) := by
  rw [split_columns,split_columns,split_columns,split_columns]
  exact triangle_cap A p d hit(A,frames (f ∘ Sum.inl) (u ∘ Sum.inl),t)
    hit(A,frames (f ∘ Sum.inr) (u ∘ Sum.inr),t)

theorem triangle_deficit :
    sweepDeficit A (triangle p) d (threeCopies f) (threeCopies u) = sweepDeficit A row₂ d f u := by
  have o : Function.Surjective (row₂).mulVec := bordered_mulVec_surjective _
  rw [(deficit_integral A _ _ _ _ (triangle_onto p)).2,(deficit_integral A _ _ _ _ o).2]
  apply integral_congr_ae
  filter_upwards with t
  have neg : -(threeCopies u) = threeCopies (-u) := by
    funext j
    rcases j with ((j|j)|j)|j <;> rfl
  rw [cut_loss A _ _ _ _ (triangle_onto p),cut_loss A _ _ _ _ o,neg,three_cap,three_cap]

theorem triangle_gain :
    sweepGain A (triangle p) (threeCopies f) (threeCopies u) d c =
      sweepGain A row₂ f u d c := by
  rw [gain_eq,gain_eq,triangle_deficit,triangle_deficit,triangle_deficit]

theorem triangle_at_two :
    sweepGain A (triangle p) (threeCopies f) (threeCopies u) 2 2 =
      arithmeticSweep A (p.fromCols 1) 2 f u := by
  rw [triangle_gain]
  simpa using border_gain A p 2 f u

end HeightGeometry.Tower
