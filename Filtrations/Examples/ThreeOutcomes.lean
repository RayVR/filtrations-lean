import Filtrations.Information.Common

/-!
# The smallest failure of interpolation for partitions

For every positive probability law on at least three outcomes, two binary
questions have no intermediate point. With at most two outcomes every
pair of flags admits all intermediate points.
-/

noncomputable section
open Classical

namespace Filtrations.Observation

variable {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)

/-- Ask whether the outcome is a and whether it is b. A third outcome c
connects these two incompatible positive answers inside the common part. -/
theorem two_questions {a b c : Ω} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hs : u + v = 1) :
    ¬ ∃ C, (shannon p hp hn).Between (Flag.single (observe fun i => i = a))
      (Flag.single (observe fun i => i = b)) C u v := by
  apply obstruction p hp hn _ _ (a := a) (b := b) _ _ hu hv hs
  · apply same_trans (b := c)
    · apply coarsen inf_le_right
      simp [hab, Ne.symm hbc]
    · apply coarsen inf_le_left
      simp [Ne.symm hac, Ne.symm hab]
  · intro i
    simp only [same_observe, eq_iff_iff, true_iff]
    rintro ⟨rfl, rfl⟩
    exact hab rfl

private theorem compare_small (hn : Fintype.card Ω ≤ 2) (X Y : Observation Ω) :
    X ≤ Y ∨ Y ≤ X := by
  by_cases h : ∀ a b, X.same a b
  · exact Or.inl (le_iff.mpr fun a b _ => h a b)
  push_neg at h
  obtain ⟨a,b,hab⟩ := h
  have hne : a ≠ b := by rintro rfl; exact hab (same_refl _ _)
  have two (i : Ω) : i = a ∨ i = b := by
    by_contra! hi
    have hc : ({i,a,b} : Finset Ω).card = 3 := by
      simp [Finset.card_insert_of_not_mem, hne, hi.1, hi.2]
    have hh := Finset.card_le_univ ({i,a,b} : Finset Ω)
    omega
  by_cases hy : Y.same a b
  · right
    apply le_iff.mpr
    intro i j _
    rcases two i with rfl | rfl <;> rcases two j with rfl | rfl <;>
      first | exact same_refl _ _ | exact hy | exact same_symm hy
  · left
    apply le_iff.mpr
    intro i j hij
    rcases two i with rfl | rfl <;> rcases two j with rfl | rfl <;>
      first | exact same_refl _ _ | exact (hy hij).elim | exact (hy (same_symm hij)).elim

/-- The criterion depends only on the number of positive atoms. -/
theorem all_midpoints_iff_card :
    (∀ A B : Flag (Observation Ω), ∃ C, (shannon p hp hn).Between A B C (1/2) (1/2)) ↔
      Fintype.card Ω ≤ 2 := by
  constructor
  · intro hall
    by_contra! hcard
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin 3) ≤ Fintype.card Ω by rw [Fintype.card_fin]; omega)
    exact two_questions p hp hn
      (f.injective.ne (by decide : (0 : Fin 3) ≠ 1))
      (f.injective.ne (by decide : (0 : Fin 3) ≠ 2))
      (f.injective.ne (by decide : (1 : Fin 3) ≠ 2))
      (u := 1/2) (v := 1/2) (by norm_num) (by norm_num) (by norm_num) (hall _ _)
  · intro hc
    haveI : Finite (Observation Ω) := Finite.of_injective
      (fun X : Observation Ω => X.same) (by
        intro X Y he
        apply OrderDual.ofDual.injective
        exact Setoid.eq_iff_rel_eq.mpr he)
    letI := Fintype.ofFinite (Observation Ω)
    rw [(shannon p hp hn).all_midpoints_iff]
    intro X Y
    rcases compare_small hc X Y with h | h
    · rw [Rank.ModularPair, inf_eq_left.mpr h, Rank.overlap_of_le _ h]
    · rw [Rank.ModularPair, inf_eq_right.mpr h, Rank.overlap_comm, Rank.overlap_of_le _ h]

end Filtrations.Observation
