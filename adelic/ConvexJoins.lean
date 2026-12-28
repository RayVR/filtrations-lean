import Lib.Convex.Bounded
import Lib.ValuedLattice.Basic

/-!
# Finite joins with a convex value

The value of a singleton is linear. Joint convexity then
fixes the effect of a common translation on a finite join.
-/

noncomputable section
open MetricLattice ValuedLattice Set Filter Topology

namespace HeightGeometry.Joins
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]


/-- A supremum over a nonempty finite index type. -/
def supAll {T : Type*} [SemilatticeSup T] (f : I → T) : T :=
  Finset.univ.sup' Finset.univ_nonempty f

section
variable {T : Type*} [SemilatticeSup T]

theorem member (f : I → T) (i : I) : f i ≤ supAll f :=
  Finset.le_sup' f (Finset.mem_univ i)

theorem upper {f : I → T} {z : T} (le : ∀ i, f i ≤ z) : supAll f ≤ z :=
  Finset.sup'_le _ _ fun i _ => le i

theorem supAll_const (x : T) : supAll (fun _ : I => x) = x := Finset.sup'_const _ _

theorem sum_index (f : I → T) (g : J → T) :
    supAll (Sum.elim f g) = supAll f ⊔ supAll g := by
  apply le_antisymm
  · refine upper ?_
    rintro (i|j)
    · exact (member f i).trans le_sup_left
    exact (member g j).trans le_sup_right
  exact sup_le (upper fun i => member (Sum.elim f g) (.inl i))
    (upper fun j => member (Sum.elim f g) (.inr j))

end

variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {L : Type*} [Lattice L] [MetricLattice L] {u : E → L} {p : E →ₗ[ℝ] ℝ}

/-- A linear singleton value and joint convexity on all finite tuples. -/
def ConvexJoins (u : E → L) (p : E →ₗ[ℝ] ℝ) : Prop :=
  (∀ x, val (u x) = p x) ∧ ∀ (I : Type) [Fintype I] [Nonempty I],
    ConvexOn ℝ univ fun a : I → E => val (supAll (u ∘ a))

omit [AddCommGroup E] [Module ℝ E] [MetricLattice L] in
theorem combine (u : E → L) (x : I → E) (y : J → E) :
    supAll (u ∘ Sum.elim x y) = supAll (u ∘ x) ⊔ supAll (u ∘ y) := by
  rw [← sum_index]
  congr 1
  funext i
  cases i <;> rfl

namespace ConvexJoins
variable (h : ConvexJoins u p)
include h

theorem translate (x : I → E) (a : E) :
    val (supAll fun i => u (x i+a)) = val (supAll (u ∘ x))+p a := by
  have line (t : ℝ) : val (supAll (u ∘ (t • fun _ : I => a))) ≤ t*p a := by
    change val (supAll fun _ : I => u (t • a)) ≤ _
    rw [supAll_const,h.1,map_smul,smul_eq_mul]
  exact (h.2 I).apply_add_eq_of_le_on_line (v := fun _ => a) line x

theorem pair_translate (x y a : E) :
    val (u (x+a) ⊔ u (y+a)) = val (u x ⊔ u y)+p a := by
  let f : Unit ⊕ Unit → E := Sum.elim (fun _ => x) (fun _ => y)
  have eq : (fun i => f i+a) = Sum.elim (fun _ : Unit => x+a) (fun _ : Unit => y+a) :=
    funext fun i => by cases i <;> rfl
  have t := h.translate f a
  change val (supAll (u ∘ fun i => f i+a)) = _ at t
  rw [eq] at t
  unfold f at t
  rw [combine,combine] at t
  simpa only [Function.comp_def,supAll_const] using t

end ConvexJoins
end HeightGeometry.Joins
