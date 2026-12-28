import PowerImage
import GaussianSweep
import FlatAddition

/-!
# Images on separate events

Zeroing the columns outside a set has the same
effect as restricting their inputs to zero. Images
on disjoint parts of the source add in dimension.
-/

noncomputable section
open ValuedModule RankModule Matrix MetricLattice
namespace HeightGeometry.Tower

variable {O I J H : Type} [CommRing O] {M : RankModule O}
  [Fintype I] [Fintype J] [Fintype H]
open Set ValuedLattice

open Classical in
def restrictColumns (p : Matrix I J O) (s : Set J) : Matrix I J O :=
  Matrix.of fun i j => if j ∈ s then p i j else 0

open Classical in
theorem image_restrict (p : Matrix I J O) (s : Set J) (V : M.Sub Unit) :
    (Sub.box (fun j => if j ∈ s then V else ⊥)).map p = (V.pow J).map (restrictColumns p s) := by
  apply eq_of_forall_ge_iff
  intro U
  rw [Windows.generates_map p _,Windows.generates_map (restrictColumns p s) (fun _ => V)]
  refine forall_congr' fun j => ?_
  by_cases h : j ∈ s
  · have e : Columns.col (restrictColumns p s) j = Columns.col p j := by
      ext i
      simp [Columns.col,restrictColumns,h]
    rw [ite_eq_left h,e]
  have e : Columns.col (restrictColumns p s) j = 0 := by
    ext i
    simp [Columns.col,restrictColumns,h]
  rw [ite_eq_right h,e,← Sub.map_le_iff_mem_hom,Sub.map_bot]
  exact iff_of_true bot_le (Submodule.zero_mem _)

theorem pow_inf (I : Type) [Fintype I] (X Y : M.Sub Unit) :
    (X.pow I ⊓ Y.pow I) = (X ⊓ Y).pow I := by
  apply Sub.ext
  intro x
  simp only [Sub.mem_inf,Sub.pow,Sub.mem_box,Sub.mem_toSubmodule,forall_and]

theorem add_images (p : Matrix I J O) (U V : J → M.Sub Unit)
    {X Y : M.Sub Unit} (l : ∀ j, U j ≤ X) (r : ∀ j, V j ≤ Y)
    (away : X ⊓ Y = ⊥) :
    dim ((Sub.box fun j => U j ⊔ V j).map p) =
      dim ((Sub.box U).map p) + dim ((Sub.box V).map p) := by
  have e := ((Windows.generates_map p U).sup (Windows.generates_map p V)).unique
    (Windows.generates_map p _)
  have left := (Sub.map_mono p (Sub.box_mono l)).trans (Sub.map_pow_le p X)
  have right := (Sub.map_mono p (Sub.box_mono r)).trans (Sub.map_pow_le p Y)
  have k := inf_le_inf left right
  rw [pow_inf,away,Sub.bot_pow,le_bot_iff] at k
  have d := val_sup_add_val_inf ((Sub.box U).map p) ((Sub.box V).map p)
  rw [k,show val (⊥ : M.Sub I) = 0 from dim_bot,add_zero] at d
  rw [← e]
  exact d

end HeightGeometry.Tower
