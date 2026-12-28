import SelectionCovers
import BasisGain

/-!
# The price is a selection

Compare two samples. At the first, take all the columns
at or above the price. At the second, the strictly
more expensive columns cannot span the direction.
One column must therefore witness both inequalities.
-/

noncomputable section
open Set HeightGeometry.Joins

namespace HeightGeometry.Columns
variable {Ω I : Type} {X : I → Ω → ℝ} {f g : Ω → ℝ}
open HeightGeometry.Bases
variable {J K : Type} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  [Fintype J] {F : J → Ω → ℝ} {v : J → V} {i : J}

theorem price_selection (ne : v i ≠ 0) (sel : ∀ j, Selection X (F j)) :
    Selection X (fun ω => price K v i (fun j => F j ω)) := by
  intro a b
  obtain ⟨j,hi,n⟩ := outside (price_attained K v i (fun j => F j a))
    (price_maximal K v i (fun j => F j b) ne)
  have lo : F j b ≤ price K v i (fun j => F j b) :=
    le_of_not_gt fun h => n (Submodule.subset_span ⟨j,h,rfl⟩)
  obtain ⟨k,l,r⟩ := sel j a b
  exact ⟨k,le_trans hi l,r.trans lo⟩

end HeightGeometry.Columns
