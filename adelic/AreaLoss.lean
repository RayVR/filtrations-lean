import IsolatedLength

/-!
# Two sweeps read a one-sided integral

The columns, frames and scores in both sweeps are fixed
before the choice of model or denominator. The matrix
in each experiment has an integral right inverse.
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

def areaLoss (t : ℝ) : ℝ :=
  ∫ u in t..(0:ℝ), full - modularRank A p d hit(A,s,u)

theorem read_loss [DecidableEq I] (le : t ≤ 0) :
    ∃ (h h' : (J ⊕ I) ⊕ I → LocalPerm) (u u' : (J ⊕ I) ⊕ I → Vec),
      ∀ (B : AdelicModel F) (d : ℕ+),
        arithmeticSweep B ((p.fromCols 1).fromCols 1) d h u -
        arithmeticSweep B ((p.fromCols 1).fromCols 1) d h' u' = areaLoss B p d s t := by
  obtain ⟨g,x,rfl⟩ := exists_frames s
  obtain ⟨h,u,_,l⟩ := opposite_reference p g x le
  obtain ⟨h',u',_,l'⟩ := opposite_reference p g x (le_refl t)
  refine ⟨h,h',u,u',fun B d => ?_⟩
  rw [l,l',area_difference B p p d _ _ le]
  rfl

theorem loss_derivative :
    Tendsto (fun u => areaLoss A p d s u / (0-u))
      (𝓝[<] (0:ℝ)) (𝓝 (full - modularRank A p d hit(A,s,0))) := by
  classical
  have l := area_reads_modular A p p d in₀(A,s) in₀(A,s) 0
  refine (l.const_sub full).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [sub_sub_cancel,area_difference A p p d _ _ (show u ≤ (0:ℝ) from le_of_lt hu)]
  rfl

theorem free_columns (le : t ≤ 0) :
    hit(A,Windows.twice I s 0 0,t) = withSpaces A I hit(A,s,t) := by
  rw [Windows.twice,column_reference,column_reference,step_const,ite_eq_left le]
  rfl

end HeightGeometry.Tower
