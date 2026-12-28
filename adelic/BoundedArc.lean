import New.Foundations.Place.Pairing

/-!
# Sums and a Lipschitz map of bounded lattices

The map need only respect the intervals for the two
given flags. A rescaling accommodates the Lipschitz bound.
-/

noncomputable section
open MeasureTheory Filter Topology Set ValuedModule RankModule MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone
open scoped RealInnerProductSpace CatZeroCone

namespace HeightGeometry.Tower
variable {O K R I : Type} [CommRing O] [CommRing K] [Algebra O K]
  [CommRing R] [Algebra O R] [Fintype I]
  {M : RankModule K} {P : PlaceModule R}
  (L : P.IntegralStructure O M)

theorem sum_test {D E : Type*} [CompleteMetricLattice D] [CompleteMetricLattice E]
    (f : BoundedOrderHom D E) (c : ℕ+)
    (bound : ∀ X Y, dist (f X) (f Y) ≤ c * dist X Y)
    (Z : RealFiltration D) (x y : RealFiltration E)
    (h : ∀ a b : ℝ, f (Z.step (a+b)) ∈ uIcc (x.step a) (y.step b)) (t : ℝ) :
    f (Z.step t) = (x ∔ y).step t := by
  let g : BoundedOrderHom D (Rescaled E c) := f
  have short : LipschitzWith 1 g := by
    apply LipschitzWith.mk_one
    intro X Y
    change dist (f X) (f Y) / c ≤ dist X Y
    exact (div_le_iff₀' (by positivity : (0:ℝ) < c)).mpr (bound X Y)
  have eq : Z.mapLipschitz g short = x.rescale c ∔ y.rescale c :=
    eq_coneAdd_of_step_mem_uIcc h
  rw [← rescale_coneAdd] at eq
  exact congrArg (fun F => RealFiltration.step F t) eq

end HeightGeometry.Tower
