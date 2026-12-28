import SweepTransport

/-!
# Characterization of the marked geometry by arithmetic sweeps

A separate sequence of denominators at each place suffices.
A single sequence of factorials is another choice. In both
tests the error may tend to zero separately for each input.
The conclusion is exact at every finite denominator.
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
variable {A} {B : AdelicModel F}

theorem geometry_from_products
    (all : ∀ w : HeightOneSpectrum (𝓞 F), ProductRanks A w B) :
    ∃! f : A.M.Hom B.M, PreservesMarks A B f ∧ SamePairings A B f := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (HeightOneSpectrum (𝓞 F)))
  obtain ⟨f,hf,r⟩ := ProductRanks.extension (all w)
  refine ⟨f,⟨hf,?_⟩,fun _ u => r _ u.1⟩
  intro v I _ y x
  exact cofinal_pairing (v := v) y x (Eventually.frequently (Eventually.of_forall
    fun k => ProductRanks.indices (all v) hf k))

theorem place_sweeps_iff_geometry :
    (∀ w : HeightOneSpectrum (𝓞 F), ∃ D : ℕ → ℕ+,
      Tendsto (fun j => orderAt (D j) w) atTop atTop ∧ ConvergeSweeps A B D) ↔
    ∃! f : A.M.Hom B.M, PreservesMarks A B f ∧ SamePairings A B f := by
  constructor
  · intro h
    apply geometry_from_products
    intro w
    obtain ⟨D,big,eq⟩ := h w
    apply ranks_from_windows
    intro I J _ _ p s n _
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact eq.window w p s big (le_of_lt ht)
  rintro ⟨f,⟨hf,k⟩,_⟩ w
  exact ⟨denominator,grow_at w,SameSweeps.converges (SamePairings.sweeps k hf) _⟩

theorem converging_iff_sweeps {D : ℕ → ℕ+}
    (big : ∀ w : HeightOneSpectrum (𝓞 F), Tendsto (fun j => orderAt (D j) w) atTop atTop) :
    ConvergeSweeps A B D ↔ SameSweeps A B := by
  refine ⟨fun h => ?_,fun h => SameSweeps.converges h D⟩
  obtain ⟨f,⟨hf,u⟩,_⟩ := place_sweeps_iff_geometry.mp fun w => ⟨D,big w,h⟩
  exact SamePairings.sweeps u hf

theorem sweeps_iff_geometry :
    SameSweeps A B ↔ ∃! f : A.M.Hom B.M, PreservesMarks A B f ∧ SamePairings A B f := by
  refine ⟨fun h => place_sweeps_iff_geometry.mp ?_,
    fun ⟨_,⟨hf,k⟩,_⟩ => SamePairings.sweeps k hf⟩
  exact fun w => ⟨denominator,grow_at w,SameSweeps.converges h _⟩

theorem sweeps_iff_graphs : SameSweeps A B ↔ SameGraphDrops A B :=
  sweeps_iff_geometry.trans graphs_iff_geometry.symm

theorem sweeps_iff_costs : SameSweeps A B ↔ EqualCosts A B :=
  sweeps_iff_geometry.trans costs_iff_geometry.symm

end HeightGeometry.Tower
