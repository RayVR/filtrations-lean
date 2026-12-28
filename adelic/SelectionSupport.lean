import LatticeChoices

/-!
# From selections to finite maxima of linear forms

For each argument take the set of inputs above the
selection there. Only finitely many such sets occur.
Each corresponding minimum lies below the selection
everywhere and attains it at that argument.
-/

noncomputable section
open Set HeightGeometry.Joins

namespace HeightGeometry.Columns
variable {Ω I : Type} {X : I → Ω → ℝ} {f g : Ω → ℝ}
variable [Fintype I] [Nonempty Ω]
  {E : Type} [AddCommGroup E] [Module ℝ E] {r : Ω → E →ₗ[ℝ] ℝ}

theorem Selection.polyhedral (h : Selection X f)
    (all : ∀ (s : Finset I) (hs : s.Nonempty),
      Polyhedral r (fun ω => s.inf' hs fun i => X i ω)) : Polyhedral r f := by
  classical
  let part (a : Ω) := Finset.univ.filter (fun i => f a ≤ X i a)
  have mem (a : Ω) (i : I) : i ∈ part a ↔ f a ≤ X i a := by simp [part]
  have ne (a : Ω) : (part a).Nonempty := by
    obtain ⟨i,p,_⟩ := h a a
    exact ⟨i,(mem a i).mpr p⟩
  let blocks : Set (Finset I) := range part
  have pos (s : ↥blocks) : s.val.Nonempty := by
    obtain ⟨a,ha⟩ := s.property
    rw [← ha]
    exact ne a
  let g (s : ↥blocks) (a : Ω) := s.val.inf' (pos s) fun i => X i a
  let _ : Nonempty ↥blocks := ⟨⟨part (Classical.arbitrary Ω),mem_range_self _⟩⟩
  have eq : f = fun a => Finset.univ.sup' Finset.univ_nonempty fun s : ↥blocks => g s a := by
    funext a
    apply le_antisymm
    · apply le_trans _ (Finset.le_sup' (fun s : ↥blocks => g s a) (Finset.mem_univ
        (⟨part a,mem_range_self a⟩ : ↥blocks)))
      exact Finset.le_inf' _ _ (fun i hi => (mem a i).mp hi)
    apply Finset.sup'_le
    rintro ⟨s,⟨b,rfl⟩⟩ _
    obtain ⟨i,hi,lo⟩ := h b a
    exact (Finset.inf'_le (fun j => X j a) ((mem b i).mpr hi)).trans lo
  rw [eq]
  exact Polyhedral.sup _ _ (F := g) fun s _ => all _ (pos s)

theorem selected {Y : I → E}
    (h : Selection (fun i a => compensation r Y a + r a (Y i)) f) :
    Polyhedral r f := h.polyhedral (shifted_minimum Y)

end HeightGeometry.Columns
