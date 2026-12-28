import StableIntercept
import SparseProducts

/-!
# A test with two shifts and three terms per row

The slope error may depend on each test and prime.
The remaining error need only tend to zero along one
sequence with unbounded depth at this prime.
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
local notation "full" => (Real.log d * Fintype.card I)
local notation "hit(" A "," s "," t ")" =>
  (RealFiltration.step (Windows.input (AdelicModel.toGaussianModel A) s) t)
variable (B : AdelicModel F) (m : J → Mark)


variable {A B} {S : Set (𝓞 F)} (hs : 1 ∈ S) (gen : AddSubgroup.closure S = ⊤)

include hs gen in
theorem binary_sparse_geometry :
    (∀ {I J : Type} [Fintype I] [Fintype J] (p : Matrix I J (𝓞 F)),
      Function.Surjective p.mulVec → RowWidth S 3 p → ∀ (g : J → LocalPerm) (z : J → Vec),
      (∀ j, (z j).2 = 0 ∨ (z j).2 = 1) →
      ∀ v : HeightOneSpectrum (𝓞 F), ∃ (D : ℕ → ℕ+) (a : ℝ),
        Tendsto (fun k => orderAt (D k) v) atTop atTop ∧
        Tendsto (fun k => arithmeticSweep A p (D k) g z - arithmeticSweep B p (D k) g z -
          Real.log (D k)*a) atTop (𝓝 0)) ↔
    ∃! f : A.M.Hom B.M, PreservesMarks A B f ∧ SamePairings A B f := by
  refine ⟨fun h => ?_,?_⟩
  case refine_2 =>
    intro u I J _ _ p _ _ g z _ v
    refine ⟨denominator,0,grow_at v,?_⟩
    simpa only [sweeps_iff_geometry.mpr u p _ g z,sub_self,mul_zero] using
      (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))
  apply geometry_from_products
  intro v
  apply sparse_products A v B hs gen
  intro R K _ _ Q o w g z t n x y hx hy
  obtain ⟨D,a,big,lim⟩ := h Q o w g z t v
  apply Eq.symm
  apply sub_eq_zero.mp
  apply unique_intercept (x := fieldSweep A Q g z - fieldSweep B Q g z - a) (deep_moduli v big)
  apply lim.congr'
  filter_upwards [big.eventually (eventually_ge_atTop n)] with k hk
  rw [← hx _ hk,← hy _ hk,sweepDeficit,sweepDeficit]
  ring

include hs gen in
theorem binary_sparse_sweeps (D : Set ℕ+)
    (deep : ∀ (v : HeightOneSpectrum (𝓞 F)) (n : ℕ), ∃ d ∈ D, n ≤ orderAt d v) :
    (∀ {I J : Type} [Fintype I] [Fintype J] (p : Matrix I J (𝓞 F)),
      Function.Surjective p.mulVec → RowWidth S 3 p → ∀ (g : J → LocalPerm) (z : J → Vec),
      (∀ j, (z j).2 = 0 ∨ (z j).2 = 1) → ∀ d ∈ D,
        arithmeticSweep A p d g z = arithmeticSweep B p d g z) ↔ SameSweeps A B := by
  refine ⟨fun h => sweeps_iff_geometry.mpr ((binary_sparse_geometry hs gen).mp ?_),?_⟩
  · intro I J _ _ p o w g z t v
    choose u mem le using deep v
    refine ⟨u,0,tendsto_atTop_mono le tendsto_id,?_⟩
    apply tendsto_const_nhds.congr
    intro k
    rw [h p o w g z t _ (mem k),sub_self,mul_zero,sub_zero]
  intro e I J _ _ p _ _ g z _ d _
  exact e p d g z

theorem binary_incidence (A B : AdelicModel ℚ) :
    (∀ {I J : Type} [Fintype I] [Fintype J] (p : Matrix I J (𝓞 ℚ)),
      Function.Surjective p.mulVec → RowWidth {1} 3 p → ∀ (g : J → LocalPerm) (z : J → Vec),
      (∀ j, (z j).2 = 0 ∨ (z j).2 = 1) → ∀ d : ℕ+,
        arithmeticSweep A p d g z = arithmeticSweep B p d g z) ↔
    ∃! f : A.M.Hom B.M, PreservesMarks A B f ∧ SamePairings A B f := by
  have deep (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) : ∃ d ∈ (Set.univ : Set ℕ+), n ≤ orderAt d v := by
    obtain ⟨k,h⟩ := ((grow_at v).eventually (eventually_ge_atTop n)).exists
    exact ⟨_,Set.mem_univ _,h⟩
  simpa only [Set.mem_univ,forall_true_left] using
    (binary_sparse_sweeps (A := A) (B := B) (Set.mem_singleton _) one_generates
      Set.univ deep).trans sweeps_iff_geometry

end HeightGeometry.Tower
