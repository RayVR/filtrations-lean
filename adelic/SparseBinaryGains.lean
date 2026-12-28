import SparseProducts

/-!
# Restrict all coefficients, row sizes, shifts and moduli at once

The test compares maxima with an explicit witness. No infinite
gain or comparison of unequal maximizing moduli is required.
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
theorem binary_maxima (D : Set ℕ+)
    (deep : ∀ (v : HeightOneSpectrum (𝓞 F)) (n : ℕ), ∃ d ∈ D, n ≤ orderAt d v) :
    (∀ {I J : Type} [Fintype I] [Fintype J] (p : Matrix I J (𝓞 F)),
      Function.Surjective p.mulVec → RowWidth S 3 p → ∀ (g : J → LocalPerm) (z : J → Vec),
      (∀ j, (z j).2 = 0 ∨ (z j).2 = 1) → ∀ d ∈ D,
      totalGain A p g z = ENNReal.ofReal (sweepGain A p g z d d) →
      totalGain B p g z = ENNReal.ofReal (sweepGain B p g z d d) →
      totalGain A p g z = totalGain B p g z) ↔
    ∃! f : A.M.Hom B.M, PreservesMarks A B f ∧ SamePairings A B f := by
  refine ⟨fun h => ?_,?_⟩
  case refine_2 =>
    intro u I J _ _ p o _ g z _ d _ _ _
    exact gains_iff_geometry.mpr u p o g z
  apply geometry_from_products
  intro v
  apply sparse_products A v B hs gen
  intro R K _ _ Q o w g z t n x y hx hy
  obtain ⟨d,hd,le⟩ := deep v n
  have dep (k : ℕ+) : n ≤ orderAt (d*k) v := by
    rw [order_mul]
    exact le.trans (Nat.le_add_right _ _)
  obtain ⟨lx,ex,mx⟩ := gain_attained A Q d g z o (fun k => hx _ (dep k))
  obtain ⟨ly,ey,my⟩ := gain_attained B Q d g z o (fun k => hy _ (dep k))
  have e := h Q o w g z t d hd (by rw [ex,mx]) (by rw [ey,my])
  rw [mx,my] at e
  exact (ENNReal.ofReal_eq_ofReal_iff lx ly).mp e

end HeightGeometry.Tower
