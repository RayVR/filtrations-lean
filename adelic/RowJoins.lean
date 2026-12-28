import New.Model.Gaussian.LogVolume.Realization
import JoinSegment

/-!
# A row of ones evaluates the join of its columns

Append a copy of any column to obtain a bordered row.
The log volume of this row is the value of a finite join.
-/

noncomputable section
open MetricLattice ValuedLattice ValuedModule Matrix Gaussian Discrete Set
open scoped NNReal

namespace HeightGeometry.Joins
variable {I : Type} [Fintype I] [Nonempty I]
  {O : Type} [CommRing O] (W : ConvexLogVolume O) (g : LocalPerm)
local notation "V" => ((Site →₀ ℝ) × ℝ)
local notation "U" => (W.lattice ∘ frame g)


theorem combine_box {M : ValuedModule O} (f : I → M.Sub Unit) (i : I) :
    (Sub.box f).mapSup (Matrix.of (fun (_ : Unit) (_ : I) => (1:O))) (f i) = supAll f := by
  have iff (D : M.Sub Unit) : (Sub.box f).mapSup
      (Matrix.of (fun (_ : Unit) (_ : I) => (1:O))) (f i) ≤ D ↔ supAll f ≤ D := by
    rw [Sub.mapSup_le_iff,Sub.mem_box_hom]
    have id : replicateCol Unit (fun _ : Unit => (1:O)) = 1 := by ext; simp
    simp only [Matrix.of_apply,id,Sub.one_mem_hom_iff_le]
    exact ⟨fun h => upper h.1,fun h => ⟨fun k => (member f k).trans h,(member f i).trans h⟩⟩
  exact le_antisymm ((iff _).mpr le_rfl) ((iff _).mp le_rfl)

theorem join_row (f : I → V) (i : I) :
    val (supAll (U ∘ f)) =
      W.vol (Matrix.of (fun (_ : Unit) (_ : I) => (1:O))).bordered
        (frames (fun _ => g) (Sum.elim f (fun _ => f i))) := by
  let v : Matrix Unit I O := Matrix.of fun _ _ => 1
  have h := W.val_bordered v (frame g ∘ f) (fun _ => frame g (f i))
  rw [Sub.box_unit] at h
  change val ((Sub.box (U ∘ f)).mapSup (Matrix.of (fun (_ : Unit) (_ : I) => (1:O))) ((U ∘ f) i)) = _ at h
  rw [combine_box] at h
  rw [show frames (fun _ => g) (Sum.elim f (fun _ : Unit => f i)) =
      Sum.elim (frame g ∘ f) (fun _ => frame g (f i)) from
        funext fun j => by cases j <;> rfl]
  exact h

theorem frame_joins : ConvexJoins U (LinearMap.snd ℝ (Site →₀ ℝ) ℝ) := by
  refine ⟨fun x => W.val_lattice _,?_⟩
  intro J fj ne
  let i := Classical.choice ne
  let v : Matrix Unit J O := Matrix.of fun _ _ => 1
  let e : (J → V) →ₗ[ℝ] (J ⊕ Unit → V) :=
    { toFun := fun f => Sum.elim f fun _ => f i
      map_add' := fun _ _ => funext fun j => by cases j <;> rfl
      map_smul' := fun _ _ => funext fun j => by cases j <;> rfl }
  simp_rw [fun f : J → V => join_row W g f i]
  exact (W.convexOn v.bordered_mulVec_surjective (fun _ => g)).comp_linearMap e

end HeightGeometry.Joins
