import SweepRanks

/-!
# Local pairings determine every common length and every sweep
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
variable {A} {B : AdelicModel F} {f : A.M.Hom B.M}

theorem SamePairings.modular (h : SamePairings A B f) :
    modularRank A p d U = modularRank B p d (f.app U) := by
  apply Finset.sum_congr rfl
  intro w hw
  have e : orderAt d w ≠ 0 := by
    intro z
    exact (Finsupp.mem_support_iff.mp hw) (by rw [order_eq,z,Nat.cast_zero])
  let : NeZero (orderAt d w) := ⟨e⟩
  have r := Indices.maps (SameTotals.indices w (n := orderAt d w) (SamePairings.totals h)) p U
  simp only [imageLength,dite_eq_right e,r]

theorem SamePairings.cut (h : SamePairings A B f) :
    cutValue A p q d U V = cutValue B p q d (f.app U) (f.app V) := by
  have e : f.app (U.directSum V) = (f.app U).directSum (f.app V) :=
    f.isLax.map_directSum _ _
  rw [cut_identity,cut_identity,h.modular p d U,h.modular q d V,
    h.modular (p.fromCols q) d (U.directSum V),e]

def SameSweeps (A B : AdelicModel F) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (p : Matrix I J (𝓞 F)) (d : ℕ+)
    (g : J → LocalPerm) (z : J → Vec), arithmeticSweep A p d g z = arithmeticSweep B p d g z

theorem SamePairings.sweeps (h : SamePairings A B f) (hf : PreservesMarks A B f) :
    SameSweeps A B := by
  intro I J _ _ P₀ d₀ l w
  apply integral_congr_ae
  filter_upwards with t
  rw [column_labels,column_labels,column_labels,column_labels,
    h.cut P₀ P₀ d₀,PreservesMarks.box hf,PreservesMarks.box hf]

theorem SameSweeps.converges (h : SameSweeps A B) (D : ℕ → ℕ+) :
    ConvergeSweeps A B D := by
  intro I J _ _ _ p g z
  apply tendsto_const_nhds.congr
  intro k
  rw [h,sub_self]

end HeightGeometry.Tower
