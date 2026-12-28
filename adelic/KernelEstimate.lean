import ScaleDepth

/-!
# The image of a kernel from deeper tests

First impose the equations at depth n+k. Multiply
the test by an element of order k. Only the first n
layers can contribute. The excess tends to zero if
the equations have finite index.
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
  {n : ℕ} [NeZero n] {k : ℕ} {a : 𝓞 F}
local notation "m" => (n+k:ℕ)
local notation "r(" j ")" => (reduction L j)
local notation "b(" I ")" => (RealFiltration.step (adicFiltration (𝓞 F) I P m) (-(m:ℝ)+n))


theorem kernel_estimate (ha : a ≠ 0) (u : divisor a v = k) (p : Matrix I J (𝓞 F))
    (U : A.M.Sub J) (q : Matrix H J (𝓞 F)) :
    (m:ℝ) * dim ((((r(m)).app U).infKer p).map (a • q)) -
        n * dim (((r(n)).app (U.infKer (p.mapAlgebraMap F))).map q) ∈
      Icc 0 ((L).truncatedIndex p U m - (L).truncatedIndex p U k) := by
  let X := (r(m)).app (U.infKer (p.mapAlgebraMap F))
  let Y := ((r(m)).app U).infKer p
  have le : X ≤ Y := (r(m)).app_infKer_le p U
  have h := RankModule.dist_map_le (a • q) (X ⊔ b(J)) (Y ⊔ b(J))
  have z := scalar_kills A v (n := n) u q
  rw [map_drop _ _ _ z,map_drop _ _ _ z,dist_of_le (Sub.map_mono (a • q) le)] at h
  have t : (m:ℝ) * dist (X ⊔ b(J)) (Y ⊔ b(J)) =
      (L).truncatedIndex p U m - (L).truncatedIndex p U k := kernel_tail L p U n k
  rw [← t,← scaled_rank A v ha u q (U.infKer (p.mapAlgebraMap F)) (n := n),← mul_sub]
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (dim_mono (Sub.map_mono (a • q) le))),
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)⟩

end HeightGeometry.Tower
