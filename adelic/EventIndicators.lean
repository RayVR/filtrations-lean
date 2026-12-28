import FlatAddition

/-!
# Integrals on a finite partition of a flat

A complementary pair divides every event into two
parts, up to sets of measure zero. A list of events
is constant on a cell once each event contains the
cell or has zero intersection with it.
-/

noncomputable section
open MeasureTheory ProbabilityTheory MetricLattice CompleteMetricLattice RealFiltration
  Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace HeightGeometry.FlatLaw.Law

variable {L : Type*} [CompleteMetricLattice L] {D : Sublattice L}
  {Ω : Type*} [MeasurableSpace Ω] {E : L → Set Ω}
  {X Y Z : L} {P : Measure Ω} [IsProbabilityMeasure P]
  (h : Law D P E)

include h

theorem full (top : ⊤ ∈ D) (one : val (⊤ : L) = 1) : E ⊤ =ᵐ[P] univ :=
  event_eq (.of_forall fun _ _ => trivial) (by rw [h.mass top,one,probReal_univ]) (h.1 _)

theorem void (z : Z ∈ D) (e : Z = ⊥) : ∀ᵐ ω ∂P, ω ∉ E Z := by
  rw [ae_iff]
  simp only [not_not,Set.ofPred_mem_eq]
  rw [← measureReal_eq_zero_iff,h.mass z,e,val_bot]

theorem partition (x : X ∈ D) (y : Y ∈ D) (z : Z ∈ D)
    (one : val (⊤ : L) = 1) (both : X ⊔ Y = ⊤) (away : X ⊓ Y = ⊥) (f : Ω → ℝ) :
    (E Z).indicator f =ᵐ[P] (E (Z ⊓ X)).indicator f + (E (Z ⊓ Y)).indicator f := by
  have u := h.sup x y
  have t : ⊤ ∈ D := both ▸ D.sup_mem x y
  rw [both] at u
  have a := (h.full t one).symm.trans u
  filter_upwards [h.inf z x,h.inf z y,h.inf x y,h.void (D.inf_mem x y) away,a]
    with ω zx zy xy none cover
  have c : ω ∈ E X ∪ E Y := cover.mp trivial
  have b : ω ∉ E X ∩ E Y := fun e => none (xy.mpr e)
  simp only [Pi.add_apply,Set.indicator,zx,zy,mem_inter_iff]
  simp only [mem_inter_iff,mem_union] at c b
  split_ifs <;> simp_all

theorem decide_on {J : Type} [Finite J] (z : Z ∈ D) (U : J → L)
    (inside : ∀ j, U j ∈ D) (dec : ∀ j, Z ≤ U j ∨ Z ⊓ U j = ⊥) :
    ∀ᵐ ω ∂P, ω ∈ E Z → {j | ω ∈ E (U j)} = {j | Z ≤ U j} := by
  have e (j) : ∀ᵐ ω ∂P, ω ∈ E Z → (ω ∈ E (U j) ↔ Z ≤ U j) := by
    by_cases a : Z ≤ U j
    · exact (h.mono z (inside j) a).mono fun _ k w => iff_of_true (k w) a
    have b := (dec j).resolve_left a
    filter_upwards [h.inf z (inside j),h.void (D.inf_mem z (inside j)) b] with ω u v w
    exact iff_of_false (fun g => v (u.mpr ⟨w,g⟩)) a
  filter_upwards [ae_all_iff.mpr e] with ω ok w
  exact Set.ext fun j => ok j w

end HeightGeometry.FlatLaw.Law
