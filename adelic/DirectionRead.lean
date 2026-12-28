import FlatDirections

/-!
# Linear projections on the probability space of an apartment
-/

noncomputable section
open MeasureTheory ProbabilityTheory CatZeroCone RealFiltration MetricLattice
  ValuedLattice CompleteMetricLattice Set Filter
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Angles
open FlatLaw
universe u
variable {L : Type u} [CompleteMetricLattice L]
  {U : Type*} [AddCommGroup U] [Module ℝ U]
  (F : U → RealFiltration L)
  (plus : ∀ x y, F (x+y) = F x ∔ F y)
  (times : ∀ (c : ℝ≥0) x, F ((c:ℝ) • x) = c • F x)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Sublattice L} {E : L → Set Ω} (h : Law D P E)
  (one : val (⊤ : L) = 1) (inside : ∀ x, (F x).StepsIn D)
local notation "r(" x ")" => FlatLaw.read E (F (x))

omit [Module ℝ U] in
include plus h inside one in
theorem read_sum (x y : U) : r(x+y) =ᵐ[P] fun ω => r(x) ω + r(y) ω := by
  have m := inside (x+y)
  rw [plus] at m ⊢
  exact h.add (inside x) (inside y) m one

omit [Module ℝ U] in
include plus h inside one in
theorem read_zero : r(0) =ᵐ[P] fun _ => 0 := by
  have eq := read_sum F plus h one inside 0 0
  rw [zero_add] at eq
  filter_upwards [eq] with ω e
  linarith only [e]

include plus times h inside one

theorem read_scale (a : ℝ) (x : U) : r(a • x) =ᵐ[P] fun ω => a * r(x) ω := by
  have good (c : ℝ) (hc : 0 < c) : r(c • x) =ᵐ[P] fun ω => c * r(x) ω := by
    have m := inside (c • x)
    rw [show F (c • x) = NNReal.mk c hc.le • F x from times ⟨c,hc.le⟩ x] at m ⊢
    exact h.scale (inside x) one (c := ⟨c,hc.le⟩) hc m
  rcases lt_trichotomy a 0 with n|e|p
  · have add := read_sum F plus h one inside (a • x) ((-a) • x)
    rw [neg_smul,add_neg_cancel] at add
    filter_upwards [add,read_zero F plus h one inside,good (-a) (neg_pos.mpr n)] with ω e z l
    rw [neg_smul] at l
    linarith only [e,z,l]
  · simpa [e] using read_zero F plus h one inside
  exact good a p

variable (gaussian : ∀ x t, val ((F x).step t) =
  (gaussianReal 0 ⟨‖F x‖^2,sq_nonneg _⟩).real (Ici t))
include gaussian

theorem read_pair (x y : U) (a b : ℝ) :
    P.map (fun ω => a * r(x) ω + b * r(y) ω) =
      gaussianReal 0 ⟨‖F (a • x + b • y)‖^2,sq_nonneg _⟩ := by
  have eq : r(a • x+b • y) =ᵐ[P] fun ω => a * r(x) ω + b * r(y) ω := by
    filter_upwards [read_sum F plus h one inside (a • x) (b • y),
      read_scale F plus times h one inside a x,read_scale F plus times h one inside b y]
      with ω add left right
    rw [add,left,right]
  let z := a • x+b • y
  have same := h.identified (inside z) one
    (ν := gaussianReal 0 (NNReal.mk (‖F z‖^2) (sq_nonneg _))) (gaussian z)
  exact (Measure.map_congr eq.symm).trans (same.map_eq.trans Measure.map_id)

end HeightGeometry.Angles
