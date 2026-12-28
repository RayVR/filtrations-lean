import JoinSegment

/-!
# The order on finite joins

The set of labels below a finite join is convex. The price
of a segment is positively homogeneous in the displacement.
-/

noncomputable section
open MetricLattice ValuedLattice Set Filter Topology

namespace HeightGeometry.Joins
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {L : Type*} [Lattice L] [MetricLattice L] {u : E → L} {p : E →ₗ[ℝ] ℝ}


namespace ConvexJoins
variable (h : ConvexJoins u p)
include h

theorem pull {V : Type} [AddCommGroup V] [Module ℝ V] (f : V →ₗ[ℝ] E) :
    ConvexJoins (u ∘ f) (p.comp f) := by
  refine ⟨fun x => h.1 _,?_⟩
  intro K inst ne
  let e : (K → V) →ₗ[ℝ] (K → E) :=
    { toFun := fun x => f ∘ x
      map_add' := fun x y => funext fun i => map_add f _ _
      map_smul' := fun c x => funext fun i => map_smul f _ _ }
  exact (h.2 K).comp_linearMap e

theorem inside_hull (A : I → E) {x : E} (hx : x ∈ convexHull ℝ (range A)) :
    u x ≤ supAll (u ∘ A) := by
  let B := supAll (u ∘ A)
  let D := ofPred fun x : E => u x ≤ B
  have mem : range A ⊆ D := by
    rintro _ ⟨i,rfl⟩
    exact member (u ∘ A) i
  have conv : Convex ℝ D := by
    let f (x : E) : I ⊕ Unit → E := Sum.elim A fun _ => x
    have eq (x : E) : supAll (u ∘ f x) = B ⊔ u x := by
      unfold f
      rw [combine]
      exact congrArg _ (supAll_const (I := Unit) (u x))
    intro y hy z hz a b ha hb hab
    have lin : a • f y+b • f z = f (a • y+b • z) := by
      funext j
      cases j with
      | inl i =>
        change a • A i+b • A i = A i
        rw [← add_smul,hab,one_smul]
      | inr => rfl
    have le := (h.2 (I ⊕ Unit)).2 (mem_univ (f y)) (mem_univ (f z)) ha hb hab
    dsimp only at le
    rw [lin,eq,eq,eq,sup_eq_left.mpr (show u y ≤ B from hy),
      sup_eq_left.mpr (show u z ≤ B from hz),← add_smul,hab,one_smul] at le
    exact (le_sup_right (a := B)).trans_eq (eq_of_le_of_val_le le_sup_left le).symm
  exact convexHull_min mem conv hx

theorem unit_scale (x : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : a+b=1) :
    val (u 0 ⊔ u (a • x)) ≤ a*val (u 0 ⊔ u x) := by
  let f (x : E) : Unit ⊕ Unit → E := Sum.elim (fun _ => 0) (fun _ => x)
  have eq (y : E) : supAll (u ∘ f y) = u 0 ⊔ u y := by
    unfold f
    rw [combine]
    simp only [Function.comp_def,supAll_const]
  have lin : a • f x+b • f 0 = f (a • x) := by
    funext i
    cases i <;> simp [f]
  have le := (h.2 (Unit ⊕ Unit)).2 (mem_univ (f x)) (mem_univ (f 0)) ha hb s
  dsimp only at le
  rwa [lin,eq,eq,eq,sup_idem,h.1,map_zero,smul_zero,add_zero,smul_eq_mul] at le

theorem scale_small (x : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : a+b=1) :
    val (u 0 ⊔ u (a • x)) = a*val (u 0 ⊔ u x) := by
  have step := submodular (u 0) (u (a • x)) (u x)
  have eq := h.pair_translate 0 (b • x) (a • x)
  rw [zero_add,add_comm,← add_smul,s,one_smul] at eq
  rw [eq,h.1] at step
  apply le_antisymm (h.unit_scale x ha hb s)
  have upper := h.unit_scale x hb ha ((add_comm b a).trans s)
  rw [show b=1-a by linarith only [s]] at upper step
  linarith only [step, upper]

theorem scale (x : E) {a : ℝ} (ha : 0 ≤ a) :
    val (u 0 ⊔ u (a • x)) = a*val (u 0 ⊔ u x) := by
  rcases le_or_gt a 1 with le|lt
  · exact h.scale_small x ha (sub_nonneg.mpr le) (by ring)
  have pos : 0 < a := by linarith
  have le := inv_le_one_of_one_le₀ lt.le
  have e := h.scale_small (a • x) (inv_nonneg.mpr ha) (sub_nonneg.mpr le) (by ring)
  rw [inv_smul_smul₀ pos.ne'] at e
  rw [e,mul_inv_cancel_left₀ pos.ne']

end ConvexJoins
end HeightGeometry.Joins
