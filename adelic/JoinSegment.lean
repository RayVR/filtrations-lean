import JoinDoubling

/-!
# The price of a common segment

A finite join and any one of its terms have the same
increase when each gains a translate. The difference of
the increases is bounded independently of the displacement.
Doubling amplifies any nonzero difference.
-/

noncomputable section
open MetricLattice ValuedLattice Set Filter Topology

namespace HeightGeometry.Joins
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {L : Type*} [Lattice L] [MetricLattice L] {u : E → L} {p : E →ₗ[ℝ] ℝ}


theorem bounded_double {E : Type*} [Add E] {f : E → ℝ} {C : ℝ}
    (bound : ∀ x, f x ≤ C) (dbl : ∀ x, f (x+x) = 2*f x) (x : E) : f x ≤ 0 := by
  by_contra! pos
  have many (n : ℕ) : ∃ y, f y = 2^n*f x := by
    induction n with
    | zero => exact ⟨x,by simp⟩
    | succ n ih =>
      obtain ⟨y,hy⟩ := ih
      exact ⟨y+y,by rw [dbl,hy,pow_succ',mul_assoc]⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C/f x) (by norm_num : (1:ℝ)<2)
  obtain ⟨y,hy⟩ := many n
  exact not_lt.mpr (hy ▸ bound y) ((div_lt_iff₀ pos).mp hn)

namespace ConvexJoins
variable (h : ConvexJoins u p)
include h

theorem increase_bound (A : I → E) (i : I) (x : E) :
    let B := fun _ : Unit => A i
    let c := val (moved u A 0)-p (A i)
    increase u A x-increase u B x ≤ c ∧ increase u B x-increase u A x ≤ c := by
  intro B c
  let S := moved u A 0
  let T := moved u A x
  have bs : moved u B 0 = u (A i) := by simp [B,moved,supAll_const]
  have bt : moved u B x = u (A i+x) := supAll_const (I := Unit) (u (A i+x))
  let s := u (A i)
  let t := u (A i+x)
  have a : s ≤ S := by rw [show S = supAll (u ∘ A) from moved_zero _ _]; exact member (u ∘ A) i
  have b : t ≤ T := member (fun j => u (A j+x)) i
  have low := val_mono (sup_le_sup a b)
  have upper₁ := submodular S s t
  have upper₂ := submodular S t T
  rw [sup_eq_left.mpr a] at upper₁
  rw [sup_eq_right.mpr b] at upper₂
  have valS : val s = p (A i) := h.1 _
  have valt : val t = p (A i)+p x := (h.1 _).trans (map_add ..)
  have valT : val T = val S+p x := h.moved_val A x
  unfold increase
  rw [bs,bt]
  change val (S ⊔ T)-val S-(val (s ⊔ t)-val s) ≤ val S-p (A i) ∧
    val (s ⊔ t)-val s-(val (S ⊔ T)-val S) ≤ val S-p (A i)
  constructor <;> linarith only [low,upper₁,upper₂,valS,valt,valT]

theorem increase_eq (A : I → E) (x : E) :
    increase u A x = val (u 0 ⊔ u x) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let B := fun _ : Unit => A i
  have eq : increase u A x = increase u B x := by
    apply le_antisymm
    · apply sub_nonpos.mp
      exact bounded_double (f := fun d => increase u A d-increase u B d)
        (fun d => (h.increase_bound A i d).1)
        (fun d => by rw [h.doubling,h.doubling,mul_sub]) x
    apply sub_nonpos.mp
    exact bounded_double (f := fun d => increase u B d-increase u A d)
      (fun d => (h.increase_bound A i d).2)
      (fun d => by rw [h.doubling,h.doubling,mul_sub]) x
  rw [eq]
  have shift := h.pair_translate 0 x (A i)
  rw [zero_add,add_comm x] at shift
  simp only [increase,B,moved,supAll_const,add_zero,h.1,shift,add_sub_cancel_right]

theorem add_segment (A : I → E) (x : E) :
    val (supAll (u ∘ Sum.elim A (fun i => A i+x))) =
      val (supAll (u ∘ A))+val (u 0 ⊔ u x) := by
  rw [combine,← h.increase_eq A x,increase,moved_zero]
  change _ = _ + (val (supAll (u ∘ A) ⊔ supAll (u ∘ fun i => A i+x))-_)
  ring

end ConvexJoins
end HeightGeometry.Joins
