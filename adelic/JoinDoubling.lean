import ConvexJoins

/-!
# Doubling a displacement doubles the increase

The triangle inequality in a modular lattice gives the
upper bound. Convexity of the join gives the lower bound.
-/

noncomputable section
open MetricLattice ValuedLattice Set Filter Topology

namespace HeightGeometry.Joins
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {L : Type*} [Lattice L] [MetricLattice L] {u : E → L} {p : E →ₗ[ℝ] ℝ}


section
variable {T : Type*} [Lattice T] [MetricLattice T]

theorem submodular (x y z : T) :
    val (x ⊔ z)+val y ≤ val (x ⊔ y)+val (y ⊔ z) := by
  have h := val_mono (show x ⊔ z ≤ (x ⊔ y) ⊔ (y ⊔ z) by order)
  have k := val_mono (show y ≤ (x ⊔ y) ⊓ (y ⊔ z) by order)
  exact (add_le_add h k).trans_eq (val_sup_add_val_inf ..)

end

/-- The join of the translates by x of all the original arguments. -/
def moved (u : E → L) (A : I → E) (x : E) : L := supAll fun i => u (A i+x)

omit [Module ℝ E] [MetricLattice L] in
theorem moved_zero (u : E → L) (A : I → E) : moved u A 0 = supAll (u ∘ A) := by
  simp [moved,Function.comp_def]

/-- The increase in value after adjoining a translate. -/
def increase (u : E → L) (A : I → E) (x : E) : ℝ :=
  val (moved u A 0 ⊔ moved u A x) - val (moved u A 0)

omit [Module ℝ E] [MetricLattice L] in
theorem moved_combine (u : E → L) (A : I → E) (d x : E) :
    moved u (Sum.elim A (fun i => A i+d)) x = moved u A x ⊔ moved u A (x+d) := by
  unfold moved
  rw [← sum_index]
  congr 1
  funext i
  cases i with
  | inl => rfl
  | inr j => exact congrArg u (show A j+d+x = A j+(x+d) by abel)

namespace ConvexJoins
variable (h : ConvexJoins u p)
include h

theorem moved_val (A : I → E) (x : E) :
    val (moved u A x) = val (moved u A 0)+p x := by
  rw [moved_zero]
  exact h.translate A x

theorem moved_pair (A : I → E) (d x : E) :
    val (moved u A x ⊔ moved u A (x+d)) =
      val (moved u A 0 ⊔ moved u A d)+p x := by
  rw [← moved_combine,h.moved_val,moved_combine,zero_add]

theorem midpoint_le (A : I → E) (d : E) :
    val (moved u A 0 ⊔ moved u A d) ≤ (1/2)*val (moved u A 0)+
      (1/2)*val (moved u A 0 ⊔ moved u A (d+d)) := by
  let f (x : E) : I ⊕ I → E := Sum.elim A fun i => A i+x
  have eq (x : E) : supAll (u ∘ f x) = moved u A 0 ⊔ moved u A x := by
    rw [← moved_zero,moved_combine,zero_add]
  have md : (1/2:ℝ) • f 0+(1/2:ℝ) • f (d+d) = f d := by
    funext i
    cases i <;> simp only [f,Pi.smul_apply,Pi.add_apply,Sum.elim_inl,Sum.elim_inr] <;> module
  have le := (h.2 (I ⊕ I)).2 (mem_univ (f 0)) (mem_univ (f (d+d)))
    one_half_pos.le one_half_pos.le (add_halves 1)
  dsimp only at le
  rw [md,eq,eq,eq,sup_idem] at le
  exact le

theorem doubling (A : I → E) (d : E) :
    increase u A (d+d) = 2*increase u A d := by
  have sub := submodular (moved u A 0) (moved u A d) (moved u A (d+d))
  rw [h.moved_val A d,h.moved_pair] at sub
  unfold increase
  linarith only [sub,h.midpoint_le A d]

end ConvexJoins
end HeightGeometry.Joins
