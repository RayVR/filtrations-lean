import Filtrations.Information.Entropy

/-!
# Uniform laws and equal cell probabilities
-/

noncomputable section
open Finset Real

namespace Filtrations.Observation
variable {Ω : Type*} [Fintype Ω]

theorem finite : Finite (Observation Ω) := Finite.of_injective
  (fun X : Observation Ω => X.same) (by
    intro X Y he
    apply OrderDual.ofDual.injective
    exact Setoid.eq_iff_rel_eq.mpr he)

def uniform (_ : Ω) : ℝ := (Fintype.card Ω : ℝ)⁻¹

variable [Nonempty Ω]

theorem uniform_pos (i : Ω) : 0 < uniform i := by
  unfold uniform
  exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos)

theorem uniform_sum : ∑ i : Ω, uniform i = 1 := by
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp [uniform, hn]

/-- The Shannon rank in natural units for a uniform sample. -/
def uniformRank (Ω : Type*) [Fintype Ω] [Nonempty Ω] : Rank (Observation Ω) :=
  shannon uniform uniform_pos uniform_sum

theorem uniformRank_apply (X : Observation Ω) :
    uniformRank Ω X = entropy uniform X := rfl

theorem uniformRank_regular (X : Observation Ω) (k : ℕ)
    (hm : ∀ i : Ω, X.mass uniform i = ((2:ℝ)^k)⁻¹) :
    uniformRank Ω X = k * Real.log 2 := by
  rw [uniformRank_apply, entropy]
  simp only [hm, Real.log_inv, Real.log_pow, ← Finset.sum_mul, uniform_sum]
  ring

end Filtrations.Observation
