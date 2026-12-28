import ShiftedMinimum

/-!
# A finite family of functions and its lattice

Call a function a selection if for any two arguments
one input lies above it at the first argument and below
it at the second. This property is stable under minima
and maxima. For finitely many inputs it implies a
representation as a maximum of subset minima.
-/

noncomputable section
open Set HeightGeometry.Joins

namespace HeightGeometry.Columns
variable {Ω I : Type} {X : I → Ω → ℝ} {f g : Ω → ℝ}

def Selection (X : I → Ω → ℝ) (f : Ω → ℝ) : Prop :=
  ∀ a b, ∃ i, f a ≤ X i a ∧ X i b ≤ f b

namespace Selection

theorem single (i : I) : Selection X (X i) := fun _ _ => ⟨i,le_rfl,le_rfl⟩

theorem min (h : Selection X f) (k : Selection X g) :
    Selection X (fun ω => Min.min (f ω) (g ω)) := by
  intro a b
  rcases le_total (f b) (g b) with le|le
  · obtain ⟨i,hi,lo⟩ := h a b
    exact ⟨i,(min_le_left ..).trans hi,le_min lo (lo.trans le)⟩
  obtain ⟨i,hi,lo⟩ := k a b
  exact ⟨i,(min_le_right ..).trans hi,le_min (lo.trans le) lo⟩

theorem max (h : Selection X f) (k : Selection X g) :
    Selection X (fun ω => Max.max (f ω) (g ω)) := by
  intro a b
  rcases le_total (f a) (g a) with le|le
  · obtain ⟨i,hi,lo⟩ := k a b
    exact ⟨i,max_le (le.trans hi) hi,lo.trans (le_max_right ..)⟩
  obtain ⟨i,hi,lo⟩ := h a b
  exact ⟨i,max_le hi (le.trans hi),lo.trans (le_max_left ..)⟩

variable {J : Type} {F : J → Ω → ℝ} {s : Finset J}

theorem inf (hs : s.Nonempty) (all : ∀ i ∈ s, Selection X (F i)) :
    Selection X (fun ω => s.inf' hs fun i => F i ω) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp only [Finset.inf'_singleton]; exact all i (by simp)
  | cons i t hi ne ih =>
    simp only [Finset.inf'_cons ne]
    exact (all i (by simp)).min (ih fun j hj => all j (by simp [hj]))

theorem sup (hs : s.Nonempty) (all : ∀ i ∈ s, Selection X (F i)) :
    Selection X (fun ω => s.sup' hs fun i => F i ω) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp only [Finset.sup'_singleton]; exact all i (by simp)
  | cons i t hi ne ih =>
    simp only [Finset.sup'_cons ne]
    exact (all i (by simp)).max (ih fun j hj => all j (by simp [hj]))

end Selection
end HeightGeometry.Columns
