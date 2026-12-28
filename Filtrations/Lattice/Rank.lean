import Mathlib.Order.ModularLattice
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Submodular ranks and conditional information

The order runs from a coarse observation to a finer one. A join records both.
All results in this file apply to infinite lattices too.
-/

noncomputable section

namespace Filtrations

/-- A normalized, strictly increasing submodular function on a lattice. -/
structure Rank (L : Type*) [Lattice L] [OrderBot L] where
  val : L → ℝ
  zero : val ⊥ = 0
  strict : StrictMono val
  submod : ∀ x y, val (x ⊔ y) + val (x ⊓ y) ≤ val x + val y

namespace Rank

variable {L : Type*} [Lattice L] [OrderBot L] (h : Rank L)

instance : CoeFun (Rank L) (fun _ => L → ℝ) := ⟨val⟩

@[simp] theorem bot : h ⊥ = 0 := h.zero

theorem mono : Monotone h := h.strict.monotone

theorem nonneg (x : L) : 0 ≤ h x := h.bot ▸ h.mono (bot_le : ⊥ ≤ x)

theorem eq_of_le {x y : L} (hxy : x ≤ y) (hr : h y ≤ h x) : x = y := by
  exact hxy.eq_or_lt.resolve_right fun hlt => not_lt_of_ge hr (h.strict hlt)

/-- The additional rank of the first observation given the second. -/
def residual (x y : L) : ℝ := h (x ⊔ y) - h y

/-- The overlap from the join formula, which can exceed the rank of the meet. -/
def overlap (x y : L) : ℝ := h x + h y - h (x ⊔ y)

/-- The conditional mutual information for the rank. -/
def conditional (x y t : L) : ℝ :=
  h (x ⊔ t) + h (y ⊔ t) - h (x ⊔ y ⊔ t) - h t

/-- Exactness of the submodular inequality at a pair. -/
def ModularPair (x y : L) : Prop := h.overlap x y = h (x ⊓ y)

theorem residual_nonneg (x y : L) : 0 ≤ h.residual x y :=
  sub_nonneg.mpr (h.mono le_sup_right)

@[simp] theorem residual_zero_iff {x y : L} : h.residual x y = 0 ↔ x ≤ y := by
  simp only [residual, sub_eq_zero]
  exact ⟨fun he => sup_eq_right.mp (h.eq_of_le le_sup_right he.le).symm,
    fun hxy => by rw [sup_eq_right.mpr hxy]⟩

theorem overlap_comm (x y : L) : h.overlap x y = h.overlap y x := by
  simp only [overlap, sup_comm x y, add_comm (h x) (h y)]

theorem meet_le_overlap (x y : L) : h (x ⊓ y) ≤ h.overlap x y := by
  unfold overlap
  linarith [h.submod x y]

theorem overlap_nonneg (x y : L) : 0 ≤ h.overlap x y :=
  (h.nonneg _).trans (h.meet_le_overlap x y)

theorem overlap_le_left (x y : L) : h.overlap x y ≤ h x := by
  unfold overlap
  linarith [h.mono (le_sup_right : y ≤ x ⊔ y)]

theorem overlap_le_right (x y : L) : h.overlap x y ≤ h y :=
  (h.overlap_comm x y).trans_le (h.overlap_le_left y x)

theorem overlap_of_le {x y : L} (hxy : x ≤ y) : h.overlap x y = h x := by
  simp [overlap, sup_eq_right.mpr hxy]

@[simp] theorem overlap_self (x : L) : h.overlap x x = h x := h.overlap_of_le le_rfl

@[simp] theorem overlap_bot_left (x : L) : h.overlap ⊥ x = 0 := by
  rw [h.overlap_of_le bot_le, h.bot]

@[simp] theorem overlap_bot_right (x : L) : h.overlap x ⊥ = 0 := by
  rw [h.overlap_comm, h.overlap_bot_left]

theorem conditional_nonneg (x y t : L) : 0 ≤ h.conditional x y t := by
  have he : x ⊔ t ⊔ (y ⊔ t) = x ⊔ y ⊔ t := by
    rw [sup_assoc, sup_left_comm t y, sup_idem, sup_assoc]
  have hs := h.submod (x ⊔ t) (y ⊔ t)
  rw [he] at hs
  have ht := h.mono (le_inf (le_sup_right : t ≤ x ⊔ t) (le_sup_right : t ≤ y ⊔ t))
  unfold conditional
  linarith

/-- The two elementary errors in the triangle argument. -/
theorem split_defect (x y t : L) :
    h t + h.overlap x y - h.overlap x t - h.overlap y t =
      h.conditional x y t + h.residual t (x ⊔ y) := by
  unfold overlap conditional residual
  rw [sup_comm t (x ⊔ y)]
  ring

theorem overlap_triangle (x y t : L) :
    h.overlap x t + h.overlap y t ≤ h t + h.overlap x y := by
  linarith [h.split_defect x y t, h.conditional_nonneg x y t, h.residual_nonneg t (x ⊔ y)]

theorem conditional_of_common {x y t : L} (hx : t ≤ x) (hy : t ≤ y) :
    h.conditional x y t = h.overlap x y - h t := by
  simp only [conditional, overlap, sup_eq_left.mpr hx, sup_eq_left.mpr hy,
    sup_eq_left.mpr (hx.trans (le_sup_left : x ≤ x ⊔ y))]

theorem modularPair_iff (x y : L) :
    h.ModularPair x y ↔ ∃ t, t ≤ x ∧ t ≤ y ∧ h.conditional x y t = 0 := by
  constructor
  · intro hm
    exact ⟨_, inf_le_left, inf_le_right, by
      rw [h.conditional_of_common inf_le_left inf_le_right, show h.overlap x y = _ from hm,
        sub_self]⟩
  · rintro ⟨t, hx, hy, ht⟩
    rw [h.conditional_of_common hx hy, sub_eq_zero] at ht
    exact le_antisymm (ht.trans_le (h.mono (le_inf hx hy))) (h.meet_le_overlap x y)

/-- A valuation with strict increase forces the modular law. -/
theorem isModularLattice (hexact : ∀ x y, h.ModularPair x y) : IsModularLattice L := by
  have law (x y : L) : h x + h y - h (x ⊔ y) = h (x ⊓ y) := hexact x y
  constructor
  intro x y z hxz
  have hsub : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z :=
    sup_le (le_inf le_sup_left hxz) (le_inf (inf_le_left.trans le_sup_right) inf_le_right)
  have h1 := law (x ⊔ y) z
  have h2 := law x (y ⊓ z)
  rw [sup_assoc, sup_left_comm x y z, sup_eq_right.mpr hxz] at h1
  rw [← inf_assoc, inf_eq_left.mpr (inf_le_left.trans hxz)] at h2
  exact (h.eq_of_le hsub (by linarith [law x y, law y z])).ge

end Rank
end Filtrations
