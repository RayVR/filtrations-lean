import ProjectionTail

/-!
# The image of a generic subspace from deeper tests

For the equation a z + p u = 0, use the first
coordinates z to approximate p U at a given depth.
Any further linear image loses at most the increase
of the index between the two depths.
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


theorem image_estimate [NeZero k] (ha : a ≠ 0) (u : divisor a v = k)
    (q : Matrix H I (𝓞 F)) :
    n * dim (((r(n)).app (U.map (p.mapAlgebraMap F))).map q) -
        n * dim (((r(n)).app ((D).infKer ((g(a)).mapAlgebraMap F))).map (q * pr)) ∈
      Icc 0 ((L).truncatedIndex p U m - (L).truncatedIndex p U k) := by
  let R := (D).infKer ((g(a)).mapAlgebraMap F)
  let X := ((r(n)).app R).map pr
  let Y := (r(n)).app (R.map ((pr).mapAlgebraMap F))
  have le : X ≤ Y := (r(n)).map_app_le pr R
  have h := RankModule.dist_map_le q X Y
  rw [dist_of_le (Sub.map_mono q le),dist_of_le le] at h
  have e : (L).truncatedIndex pr R n = n * (dim Y - dim X) := by
    unfold Y X
    rw [length_image,Reduction.dim_app,mul_sub]
  rw [← projected_index A v p U ha u,e,← solve_field A p U ha,
    ← Sub.map_map,← mul_sub]
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (dim_mono (Sub.map_mono q le))),
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)⟩

end HeightGeometry.Tower
