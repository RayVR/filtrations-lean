import ScalarColumns
import BallDeficit

/-!
# One matrix isolates a truncated rank deficit

The target is full over the field. Away from the chosen
prime one block is onto. At that prime, higher precision
gives the same index as the requested depth.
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

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
  (p : Matrix I J (𝓞 F)) (U : A.M.Sub J) {a b : 𝓞 F} {n m : ℕ} [NeZero m]

local notation "Q(" k ")" => (adicQuotient (𝓞 F) P k)
local notation "Ξ(" k ")" => (adicFiltration (𝓞 F) I P k)
local notation "c(" a ")" => (a • (1 : Matrix I I (𝓞 F)))


theorem augmented_onto (ha : a ≠ 0) (b : 𝓞 F) :
    (withSpaces A I U).map ((withScalars p a b).mapAlgebraMap F) = ⊤ := by
  have e : (c(a)).mapAlgebraMap F = (a:F) • (1 : Matrix I I F) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.mapAlgebraMap,hij]
  have ne := RingOfIntegers.coe_ne_zero_iff.mpr ha
  rw [withScalars,withSpaces,Matrix.mapAlgebraMap,fromCols_map,fromCols_map,map_sum,map_sum]
  rw [show (c(a)).map (algebraMap (𝓞 F) F) = _ from e,Sub.map_smul_of_isUnit
    (isUnit_iff_ne_zero.mpr ne),Sub.map_one,sup_top_eq,top_sup_eq]

theorem augmented_index (ha : a ≠ 0) (b : 𝓞 F) :
    (L).truncatedIndex (withScalars p a b) (withSpaces A I U) m =
      m * (Fintype.card I - dim ((((L).reduction m).app (withSpaces A I U)).map
        (withScalars p a b))) := by
  rw [length_image,augmented_onto A p U ha,dim_top]

theorem at_place [NeZero n] (ha : a ≠ 0) (u : divisor a v = n)
    (hb : b ∈ v.asIdeal^n) (h : n ≤ m) :
    (L).truncatedIndex (withScalars p a b) (withSpaces A I U) m =
      (L).truncatedIndex p U n +
        n * (Fintype.card I - dim (U.map (p.mapAlgebraMap F))) := by
  rw [augmented_index A v p U ha,enlarged_here A v p U ha u hb h,deficit_cap L p U h]

theorem away_from_place (ha : a ≠ 0)
    (h : (a ≠ 0 ∧ divisor a v = 0) ∨ (b ≠ 0 ∧ divisor b v = 0)) :
    (L).truncatedIndex (withScalars p a b) (withSpaces A I U) m = 0 := by
  rw [augmented_index A v p U ha,enlarged_there A v p U h,dim_top,sub_self,mul_zero]

end HeightGeometry.Tower
