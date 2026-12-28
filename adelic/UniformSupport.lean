import EnvelopeNorm

/-!
# A uniform inequality at the original stages

A moving test object may be chosen after each stage. Consequently
a limiting inequality on all such objects is a uniform asymptotic
inequality. A lower bound on costs suffices. No compactness of the
space of objects is necessary.
-/

noncomputable section
open Filter Topology

namespace HeightGeometry

local notation "U" => (hyperfilter ℕ)

theorem uniform_support {L : Type*} (ok : L → Prop) (base : ∃ z, ok z)
    (cost score : ℕ → L → ℝ) (limit : (ℕ → L) → ℝ)
    (trace : ∀ S : ℕ → L, Tendsto (fun k => score k (S k)) U (𝓝 (limit S)))
    (lower : ∃ D : ℝ, ∀ k A, -D ≤ cost k A) :
    (∀ (S : ℕ → L) (c : ℕ → ℝ) (b : ℝ), Tendsto c U (𝓝 b) →
      (∀ k, ok (S k) ∧ cost k (S k) ≤ c k) → limit S ≤ b) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in U, ∀ A, ok A → score k A ≤ cost k A + ε := by
  constructor
  · intro all ε pos
    by_contra bad
    obtain ⟨D,lb⟩ := lower
    obtain ⟨z,hz⟩ := base
    have choose_at (k : ℕ) : ∃ A, ok A ∧
        (¬ (∀ B, ok B → score k B ≤ cost k B + ε) → cost k A + ε < score k A) := by
      by_cases good : ∀ B, ok B → score k B ≤ cost k B + ε
      · exact ⟨z,hz,fun h => (h good).elim⟩
      push Not at good
      obtain ⟨A,hA,lt⟩ := good
      exact ⟨A,hA,fun _ => lt⟩
    choose S admissible fails using choose_at
    have low := Ultrafilter.eventually_not.mpr bad
    let c k := cost k (S k)
    have bd : ∀ᶠ k in U, ‖c k‖ ≤ max D (limit S + 1) := by
      filter_upwards [low,(trace S).eventually_le_const (lt_add_one _)] with k hk h
      rw [Real.norm_eq_abs,abs_le]
      exact ⟨(neg_le_neg (le_max_left _ _)).trans (lb _ _),
        ((lt_add_of_pos_right _ pos).trans (fails k hk)).le.trans (h.trans (le_max_right _ _))⟩
    have t := (hyperfilter ℕ).tendsto_limUnder_of_norm_le bd
    have le := all S c _ t (fun k => ⟨admissible k,le_rfl⟩)
    have loss := le_of_tendsto_of_tendsto (t.add_const ε) (trace S)
      (low.mono fun k h => (fails k h).le)
    linarith
  intro uniform S c b lim mem
  apply le_of_forall_pos_le_add
  intro ε pos
  refine le_of_tendsto_of_tendsto (trace S) (lim.add_const ε) ?_
  filter_upwards [uniform ε pos] with k hk
  exact (hk _ (mem k).1).trans (add_le_add_left (mem k).2 _)

end HeightGeometry
