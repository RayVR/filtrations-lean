import SignedLevels

/-!
# Greedy support for a submodular cut

Remove a point of minimum score. Give it the marginal
value at the full set. This keeps all strict upper levels
tight, even when several points attain the minimum.
-/

noncomputable section
open Finset MeasureTheory
namespace HeightGeometry.Cuts
variable {I : Type} [DecidableEq I] {c : Finset I → ℝ}
  (null : c ∅ = 0)
  (sub : ∀ a b, c (a ∪ b) + c (a ∩ b) ≤ c a + c b)
  (x y : I → ℝ)
local notation "up(" S "," x "," t ")" => (Finset.filter (fun i => t < x i) S)

include sub null in
theorem greedy_weights (s : Finset I) :
    ∃ w : I → ℝ, (∀ a ⊆ s, ∑ i ∈ a, w i ≤ c a) ∧
      ∑ i ∈ s, w i = c s ∧ ∀ t : ℝ, ∑ i ∈ up(s,x,t), w i = c up(s,x,t) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · exact ⟨0,by simp [null]⟩
    obtain ⟨j,hj,small⟩ := Finset.exists_min_image s x hs
    let b := s.erase j
    obtain ⟨u,le,eq,levels⟩ := ih b (Finset.erase_ssubset hj)
    let w := Function.update u j (c s-c b)
    have off (a : Finset I) (e : j ∉ a) : ∑ i ∈ a, w i = ∑ i ∈ a, u i := by
      apply Finset.sum_congr rfl
      intro k hk
      exact Function.update_of_ne (show k ≠ j by rintro rfl; contradiction) _ _
    have full : ∑ i ∈ s, w i = c s := by
      rw [← add_sum_erase s w hj,off _ (notMem_erase _ _),eq]
      simp [w,b]
    refine ⟨w,?_,full,?_⟩
    · intro a ha
      by_cases e : j ∈ a
      · have h : a ∪ b = s := by
          ext i
          simp only [b,mem_union,mem_erase]
          exact ⟨fun l => l.elim (fun h => ha h) And.right,fun k =>
            (eq_or_ne i j).elim (fun g => Or.inl (g.symm ▸ e)) (fun g => Or.inr ⟨g,k⟩)⟩
        have r : a ∩ b = a.erase j := by
          ext i
          simp only [b,mem_inter,mem_erase]
          exact ⟨fun t => ⟨t.2.1,t.1⟩,fun t => ⟨t.2,t.1,ha t.2⟩⟩
        have z := sub a b
        rw [h,r] at z
        rw [← add_sum_erase a w e,off _ (notMem_erase _ _),
          show w j = c s - c b from Function.update_self ..]
        linarith only [z,le (a.erase j) (Finset.erase_subset_erase j ha)]
      rw [off a e]
      exact le a fun i hi => mem_erase.mpr ⟨fun he => e (he ▸ hi),ha hi⟩
    intro t
    by_cases e : t < x j
    · rw [filter_true_of_mem (fun i hi => e.trans_le (small i hi))]
      exact full
    have g : up(s,x,t) = up(b,x,t) := by
      ext i
      simp only [b,mem_filter,mem_erase]
      exact ⟨fun z => ⟨⟨fun hi => e (hi ▸ z.2),z.1⟩,z.2⟩,fun z => ⟨z.1.2,z.2⟩⟩
    rw [g,off _ (by simp [b]),levels]

end HeightGeometry.Cuts
