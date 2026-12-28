import RankMinimum

/-!
# Optimization on a closed sublattice

A continuous submodular function has a least minimizer on
a closed sublattice that contains both endpoints.
-/

noncomputable section
open MetricLattice CompleteMetricLattice ValuedLattice Set
namespace HeightGeometry.Optimization
variable {L : Type*} [CompleteMetricLattice L] {D : Sublattice L}
  (closed : IsClosed (D : Set L)) (top : ⊤ ∈ D) (bot : ⊥ ∈ D)
  (f : L → ℝ) (cont : Continuous f) (low : BddBelow (range f))
  (sub : ∀ x ∈ D, ∀ y ∈ D, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y)

include closed top bot cont low sub

theorem least_restricted :
    ∃ u ∈ D, (∀ v ∈ D, f u ≤ f v) ∧ ∀ v ∈ D, f v ≤ f u → u ≤ v := by
  let _ : CompleteMetricLattice D := {
    toLattice := inferInstance
    toBoundedOrder := Subtype.boundedOrder bot top
    val := fun x => val x.val
    val_sup_add_val_inf := fun x y => val_sup_add_val_inf x.val y.val
    dist_eq := fun x y => dist_eq x.val y.val
    toCompleteSpace := closed.completeSpace_coe
    val_bot := val_bot (L := L) }
  obtain ⟨u,b,h⟩ := least_minimum (fun x : D => f x.val)
    (cont.comp continuous_subtype_val) (low.mono (range_comp_subset_range _ _))
    (fun x y => sub x x.property y y.property)
  exact ⟨u.val,u.property,fun v w => b ⟨v,w⟩,fun v w => h ⟨v,w⟩⟩

end HeightGeometry.Optimization
