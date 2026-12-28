import Mathlib

/-!
# An energy estimate for a family of translations

For a function that changes by a sign under each
translation, one sign change suffices. Every
rectangle with that increment has a sign change
at a corner.
-/

noncomputable section
namespace HeightGeometry.CutMetric

variable {G U V : Type} [AddCommGroup G] [AddCommGroup U] [AddCommGroup V]
  [Fintype G] [Fintype U] [Fintype V]
  (r : U → V → G) (t : G)
  (add₁ : ∀ u w v, r (u+w) v = r u v + r w v)
  (add₂ : ∀ u v z, r u (v+z) = r u v + r u z)
  (gen : ∀ f : G → ℝ, (∀ u v x, f (x+r u v) = f x) → ∀ x, f (x+t) = f x)
  (two : ∀ a : G, a+a = 0)

def energy (f : G → ℝ) (a : G) : ℝ := ∑ x, (f (x+a) - f x)^2

theorem energy_nonneg (f : G → ℝ) (a : G) : 0 ≤ energy f a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype U] [Fintype V] in
theorem sign_energy (f : G → ℝ)
    (sign : ∀ a, (∀ x, f (x+a) = f x) ∨ (∀ x, f (x+a) = -f x))
    {a : G} (flip : ¬∀ x, f (x+a) = f x) : energy f t ≤ energy f a := by
  rcases sign t with s|s
  · simpa [energy,s] using energy_nonneg f a
  have k := (sign a).resolve_left flip
  exact le_of_eq (by simp [energy,s,k])

include add₁ add₂ in
omit [Fintype U] [Fintype V] [Fintype G] in
theorem rectangle (u w : U) (v z : V) (f : G → ℝ)
    (a : ∀ x, f (x+r u v) = f x) (b : ∀ x, f (x+r (u+w) v) = f x)
    (c : ∀ x, f (x+r u (v+z)) = f x) (d : ∀ x, f (x+r (u+w) (v+z)) = f x) :
    ∀ x, f (x+r w z) = f x := by
  have h (p : V) (l : ∀ x, f (x+r u p) = f x) (m : ∀ x, f (x+r (u+w) p) = f x) (x) :
      f (x+r w p) = f x := by
    rw [← l (x+r w p),add_assoc,add_comm (r w p),← add₁,m]
  intro x
  rw [← h v a b (x+r w z),add_assoc,add_comm (r w z),← add₂,h (v+z) c d]

include add₁ add₂ gen in
theorem sign_bound (f : G → ℝ)
    (sign : ∀ a, (∀ x, f (x+a) = f x) ∨ (∀ x, f (x+a) = -f x)) :
    (Fintype.card U:ℝ) * Fintype.card V * energy f t ≤
      4 * ∑ u, ∑ v, energy f (r u v) := by
  by_cases inv : ∀ u v x, f (x+r u v) = f x
  · have h := gen f inv
    have z : energy f t = 0 := by simp [energy,h]
    rw [z,mul_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => energy_nonneg ..)
  obtain ⟨w,z,m⟩ := not_forall.mp inv |>.imp fun _ g => not_forall.mp g
  let h (u : U) (v : V) := energy f (r u v)
  have l (u v) : energy f t ≤ h u v + h (u+w) v + h u (v+z) + h (u+w) (v+z) := by
    have cover : (¬∀ x, f (x+r u v) = f x) ∨ (¬∀ x, f (x+r (u+w) v) = f x) ∨
        (¬∀ x, f (x+r u (v+z)) = f x) ∨ (¬∀ x, f (x+r (u+w) (v+z)) = f x) :=
      not_and_or.mp (fun e => m (rectangle r add₁ add₂ u w v z f e.1 e.2.1 e.2.2.1 e.2.2.2)) |>.imp_right
        fun e => (not_and_or.mp e).imp_right not_and_or.mp
    have p (i j) : 0 ≤ h i j := energy_nonneg ..
    have q (i j) (e : ¬∀ x, f (x+r i j) = f x) : energy f t ≤ h i j := sign_energy t f sign e
    rcases cover with e|e|e|e <;>
      linarith only [q _ _ e,p u v,p (u+w) v,p u (v+z),p (u+w) (v+z)]
  have k := Finset.sum_le_sum (s := Finset.univ) fun u _ =>
    Finset.sum_le_sum (s := Finset.univ) fun v _ => l u v
  have Vsum (u) : ∑ v, h u (v+z) = ∑ v, h u v := Equiv.sum_comp (Equiv.addRight z) _
  have Usum : ∑ u, (∑ v, h (u+w) v) = ∑ u, ∑ v, h u v :=
    Equiv.sum_comp (Equiv.addRight w) (fun u => ∑ v, h u v)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Vsum,Usum] at k
  change _ ≤ 4 * ∑ u, ∑ v, h u v
  linarith only [k]

end HeightGeometry.CutMetric
