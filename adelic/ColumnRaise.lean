import ColumnSeparation

/-!
# Change one column in a span

When the new domain contains the old one, the new image
is the sum of the old image and the new column image.
Relative rank and nullity give its change of value.
-/

noncomputable section
open Set Matrix ValuedModule MetricLattice ValuedLattice
namespace HeightGeometry.Columns
variable {K R I : Type} [Field K] [Fintype R] {M : ValuedModule K}
  {v : I → Matrix R Unit K} {U : I → M.Sub Unit} {B : M.Sub R}
  {A C : M.Sub Unit} {i : I}
variable {V : I → M.Sub Unit}

theorem Generates.raise (gen : Generates v U B) (off : ∀ j, j ≠ i → V j = U j)
    (inc : U i ≤ V i) : Generates v V ((V i).mapSup (v i) B) := by
  intro D
  rw [Sub.mapSup_le_iff,gen D]
  constructor
  · rintro ⟨h,all⟩ j
    by_cases e : j = i
    · exact e.symm ▸ h
    rw [off j e]
    exact all j
  intro all
  refine ⟨all i,fun j => ?_⟩
  by_cases e : j = i
  · subst j
    exact Sub.hom_mono inc le_rfl (all i)
  rw [← off j e]
  exact all j

theorem zero_image (h : v i = 0) : A.mapSup (v i) B = B := by
  refine le_antisymm (Sub.mapSup_le_iff.mpr ⟨?_,le_rfl⟩) (Sub.mapSup_le_iff.mp le_rfl).2
  rw [h]
  exact zero_mem _

theorem increase :
    val (A.mapSup (v i) B) = val B + (val A - val (A.infComap (v i) B)) := by
  have eq : val (A.mapSup (v i) B) + val (A.infComap (v i) B) = val A + val B :=
    M.modular A (v i) B
  linarith only [eq]

end HeightGeometry.Columns
