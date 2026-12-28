import ShiftEnergy

/-!
# The rank one energy inequality

On a finite additive group of exponent two, every
translation splits a function into an even and an
odd part. The two energies add by the parallelogram
identity. This proves the estimate without any
assumption on the test function.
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

theorem split_energy (f : G → ℝ) (a : G) :
    energy (fun x => f x + f (x+a)) t + energy (fun x => f x - f (x+a)) t =
    4 * energy f t := by
  let h (x) := (f (x+t) - f x)^2
  have eq (x) : (f (x+t) + f (x+t+a) - (f x + f (x+a))) ^ 2 +
      (f (x+t) - f (x+t+a) - (f x - f (x+a))) ^ 2 = 2*h x + 2*h (x+a) := by
    unfold h
    rw [add_right_comm x t a]
    ring
  have e : ∑ x, h (x+a) = ∑ x, h x := Equiv.sum_comp (Equiv.addRight a) _
  rw [energy,energy,← Finset.sum_add_distrib]
  simp only [eq,Finset.sum_add_distrib,← Finset.mul_sum,e]
  change _ = 4 * ∑ x, h x
  ring

include add₁ add₂ gen two

theorem translation_energy (f : G → ℝ) :
    (Fintype.card U:ℝ) * Fintype.card V * energy f t ≤
      4 * ∑ u, ∑ v, energy f (r u v) := by
  classical
  suffices ∀ s : Finset G,
      (∀ a ∉ s, (∀ x, f (x+a) = f x) ∨ (∀ x, f (x+a) = -f x)) →
      (Fintype.card U:ℝ) * Fintype.card V * energy f t ≤
        4 * ∑ u, ∑ v, energy f (r u v) from this Finset.univ (by simp)
  intro s
  induction s using Finset.induction_on generalizing f with
  | empty =>
    intro h
    exact sign_bound r t add₁ add₂ gen f fun a => h a (by simp)
  | @insert a s _ ih =>
    intro h
    have plus := ih (fun x => f x + f (x+a)) (by
      intro b hb
      by_cases e : b = a
      · subst b
        left
        intro x
        rw [add_assoc,two,add_zero,add_comm]
      rcases h b (by simp [e,hb]) with p|p
      · exact Or.inl (fun x => by rw [add_right_comm x b a,p,p])
      exact Or.inr (fun x => by rw [add_right_comm x b a,p,p]; ring))
    have minus := ih (fun x => f x - f (x+a)) (by
      intro b hb
      by_cases e : b = a
      · subst b
        right
        intro x
        rw [add_assoc,two,add_zero,neg_sub]
      rcases h b (by simp [e,hb]) with p|p
      · exact Or.inl (fun x => by rw [add_right_comm x b a,p,p])
      exact Or.inr (fun x => by rw [add_right_comm x b a,p,p]; ring))
    have k := add_le_add plus minus
    rw [← mul_add,split_energy,← mul_add,← Finset.sum_add_distrib] at k
    simp only [← Finset.sum_add_distrib,split_energy,← Finset.mul_sum] at k
    linarith only [k]

end HeightGeometry.CutMetric
