import BinaryImages
import SweepGeometry

/-!
# Two prescribed real shifts recover all marked subspaces and local pairings

The available moduli need only reach each prescribed prime depth.
They need not be ordered by divisibility.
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


variable {A B}

theorem two_shift_geometry (D : Set ℕ+)
    (deep : ∀ (v : HeightOneSpectrum (𝓞 F)) (n : ℕ), ∃ d ∈ D, n ≤ orderAt d v) :
    (∀ {I J : Type} [Fintype I] [Fintype J] (p : Matrix I J (𝓞 F)),
      Function.Surjective p.mulVec → ∀ d ∈ D, ∀ (g : J → LocalPerm) (z : J → Vec),
      (∀ j, (z j).2 = 0 ∨ (z j).2 = 1) →
      arithmeticSweep A p d g z = arithmeticSweep B p d g z) ↔
    ∃! f : A.M.Hom B.M, PreservesMarks A B f ∧ SamePairings A B f := by
  classical
  refine ⟨fun h => ?_,?_⟩
  case refine_2 =>
    intro k I J _ _ p _ d _ g z _
    exact sweeps_iff_geometry.mpr k p d g z
  apply geometry_from_products
  intro v J _ m I _ p n _
  obtain ⟨d,hd,depth⟩ := deep v n
  obtain ⟨a,b,ha,w,hb,away⟩ := separate_places v n
  let q := withScalars p a b
  let u : I → Mark := fun _ => (0,0)
  have e := binary_images A q d B ((m ⊕ᵥ u) ⊕ᵥ u)
    (h _ (Matrix.bordered_mulVec_surjective (q.fromCols 1)) d hd)
  simp only [marked_sum,u,marked_free] at e
  have k := isolated_length A v p d (markedBox A m) ha w hb away depth
  rw [withSpaces,e] at k
  have r := k.symm.trans (isolated_length B v p d (markedBox B m) ha w hb away depth)
  exact sub_right_injective (mul_left_cancel₀
    (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n:ℝ) ≠ 0)
    (mul_left_cancel₀ v.normalizedLogNorm_pos.ne' r))

end HeightGeometry.Tower
