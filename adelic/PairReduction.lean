import CommonImage
import ReductionFlat
import FrameAmbiguity

/-!
# Reduction preserves the sum of two compatible steps

The complement is taken in the closed distributive
lattice of their common frame. Reduction separates
the two pieces at every depth.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set
open scoped NNReal
namespace HeightGeometry.Tower
open Gaussian Discrete Discrete.PartitionProfile AdelicModel Branch MeasureTheory
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : HeightOneSpectrum (𝓞 F)) (d : ℕ+) {n : ℕ} [NeZero n]
local notation "L" => (LocalLattices.toIntegralStructure (A.lattices v))
local notation "R" => (reduction L n)
local notation "st(" u "," t ")" => (RealFiltration.step (GaussianModel.filtration (AdelicModel.toGaussianModel A) (ofCoeffs u)) t)
local notation "T" => (Unit ⊕ Unit)
local notation "Vec" => ((Site →₀ ℝ) × ℝ)
local notation "row(" O ")" => (Matrix.of fun (_ : Unit) (_ : T) => (1:O))
local notation "s₀(" g "," ξ ")" => (frame g (ξ,0))
local notation "cut(" s "," t ")" => (RealFiltration.step (Windows.input (AdelicModel.toGaussianModel A) s) t)

theorem sum_onto {O : Type} [CommRing O] : Function.Surjective (row(O)).mulVec := by
  have h : (1 : Matrix Unit Unit O).bordered = row(O) := by
    ext i j
    cases j <;> simp [Matrix.bordered]
  rw [← h]
  exact Matrix.bordered_mulVec_surjective _

theorem pair_map {O : Type} [CommRing O] {M : RankModule O} (x y : M.Sub Unit) :
    (x.directSum y).map row(O) = x ⊔ y := by
  have r : row(O) = (1 : Matrix Unit Unit O).fromCols 1 := by
    ext i j
    cases j <;> simp
  rw [r]
  simpa [Sub.mapSup_eq] using Sub.map_directSum_mul_fromCols x
    (1 : Matrix Unit Unit O) (1 : Matrix Unit Unit O) y (1 : Matrix Unit Unit O)

theorem unshifted_index (ξ ζ : Site →₀ ℝ) (a b : ℝ) :
    (L).truncatedIndex row(𝓞 F) ((st(ξ,a)).directSum st(ζ,b)) n = 0 := by
  have e : (row(𝓞 F)).mapAlgebraMap F = row(F) := by ext; simp [Matrix.mapAlgebraMap]
  obtain ⟨_,_,_,_,_,all,r⟩ := reduction_flat A
  have u := (r v n _ (all ξ a) _ (all ζ b)).1
  rw [length_image,e,(R).isLax.map_directSum,pair_map,pair_map,← u,
    Reduction.dim_app,sub_self,mul_zero]

end HeightGeometry.Tower
