import ScalarColumns
import KernelEstimate

/-!
# A presentation of the image by a scaled equation

Use the solutions of a z + p u = 0 with u in U.
The first coordinates give exactly p U over the field.
At the chosen prime, the index of the equation
stops growing once the depth reaches the order of a.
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

variable [DecidableEq I] (p : Matrix I J (𝓞 F)) (U : A.M.Sub J)
local notation "D" => (Sub.directSum (⊤ : A.M.Sub I) U)
local notation "c(" a ")" => (a • (1 : Matrix I I (𝓞 F)))
local notation "g(" a ")" => (Matrix.fromCols c(a) p)
local notation "pr" => (Matrix.fromCols (1 : Matrix I I (𝓞 F)) (0 : Matrix I J (𝓞 F)))


omit [NumberField F] [Fintype I] in
theorem scalar_over_field (a : 𝓞 F) :
    (c(a)).mapAlgebraMap F = (a:F) • (1 : Matrix I I F) := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.mapAlgebraMap,hij]

theorem padded_onto (ha : a ≠ 0) :
    (D).map ((g(a)).mapAlgebraMap F) = ⊤ := by
  have ne := RingOfIntegers.coe_ne_zero_iff.mpr ha
  rw [Matrix.mapAlgebraMap,fromCols_map,map_sum]
  rw [show (c(a)).map (algebraMap (𝓞 F) F) = _ from scalar_over_field a,
    Sub.map_smul_of_isUnit (isUnit_iff_ne_zero.mpr ne),Sub.map_one,top_sup_eq]

theorem solve_field (ha : a ≠ 0) :
    ((D).infKer ((g(a)).mapAlgebraMap F)).map ((pr).mapAlgebraMap F) =
      U.map (p.mapAlgebraMap F) := by
  have ne := RingOfIntegers.coe_ne_zero_iff.mpr ha
  have e := Sub.map_infKer_directSum (⊤ : A.M.Sub I) 1 ((a:F) • (1 : Matrix I I F))
    U (p.mapAlgebraMap F)
  rw [mul_one,Sub.map_one,Sub.infComap_smul_of_isUnit
    (isUnit_iff_ne_zero.mpr ne),Sub.infComap_one,top_inf_eq] at e
  have h : (g(a)).mapAlgebraMap F = ((a:F) • (1 : Matrix I I F)).fromCols
      (p.mapAlgebraMap F) := by
    rw [Matrix.mapAlgebraMap,fromCols_map,show (c(a)).map (algebraMap (𝓞 F) F) = _
      from scalar_over_field a]
  rw [h]
  simpa [fromCols_map] using! e

theorem padded_index (ha : a ≠ 0) (u : divisor a v = k) [NeZero k] {d : ℕ} [NeZero d]
    (h : k ≤ d) :
    (L).truncatedIndex g(a) D d = (L).truncatedIndex p U k +
      k * (Fintype.card I - dim (U.map (p.mapAlgebraMap F))) := by
  rw [length_image,padded_onto A p U ha,dim_top,reduced_sum,Reduction.app_top,
    scalar_ball A v ha u h,sup_comm,deficit_cap L p U h]

end HeightGeometry.Tower
