import Filtrations.Geometry.Midpoint

/-!
# Pairings for two levels

An observation X persists to weight one. An additional observation Y
persists to weight r, where 0 < r ≤ 1.
-/

noncomputable section
open MeasureTheory Filter

namespace Filtrations
variable {L : Type*} [Lattice L] [BoundedOrder L]

namespace Flag

def two (x y : L) {r : ℝ} (hr : 0 < r) : Flag L :=
  (single x).join ((single y).dilate r hr)

theorem two_pos (x y : L) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    two x y hr t = (if t ≤ 1 then x else ⊥) ⊔ (if t ≤ r then y else ⊥) := by
  rw [two, join_apply, single_pos _ ht, dilate_single _ hr ht]

end Flag

namespace Rank

open Quadrant
variable (h : Rank L)

theorem pairing_two_left (x y : L) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (A : Flag L) :
    h.pairing (Flag.two x y hr) A =
      (1-r)*h.pairing (Flag.single x) A + r*h.pairing (Flag.single (x ⊔ y)) A := by
  let X := Flag.single x
  let Z := Flag.single (x ⊔ y)
  have he : h.kernel (Flag.two x y hr) A =ᵐ[area]
      fun p => h.kernel X A p - h.kernel (X.dilate r hr) A p + h.kernel (Z.dilate r hr) A p := by
    filter_upwards [Quadrant.pos] with p hp
    simp only [kernel, Flag.two_pos x y hr hp.1, X, Z, Flag.dilate_single _ hr hp.1,
      Flag.single_pos _ hp.1]
    by_cases hs : p.1 ≤ r
    · simp [hs, hs.trans hr']
    · simp [hs]
  unfold pairing
  erw [integral_congr_ae he,
    integral_add ((h.integrable_kernel X A).sub (h.integrable_kernel (X.dilate r hr) A))
      (h.integrable_kernel (Z.dilate r hr) A),
    integral_sub (h.integrable_kernel X A) (h.integrable_kernel (X.dilate r hr) A)]
  change h.pairing X A - h.pairing (X.dilate r hr) A + h.pairing (Z.dilate r hr) A =
    (1-r)*h.pairing X A + r*h.pairing Z A
  rw [h.pairing_dilate_left, h.pairing_dilate_left]
  ring

theorem pairing_two_right (x y : L) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (A : Flag L) :
    h.pairing A (Flag.two x y hr) =
      (1-r)*h.pairing A (Flag.single x) + r*h.pairing A (Flag.single (x ⊔ y)) := by
  rw [h.pairing_comm, h.pairing_two_left _ _ _ hr', h.pairing_comm A (Flag.single x),
    h.pairing_comm A (Flag.single (x ⊔ y))]

theorem pairing_two_self (x y : L) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    h.pairing (Flag.two x y hr) (Flag.two x y hr) = (1-r^2)*h x + r^2*h (x ⊔ y) := by
  rw [h.pairing_two_left x y hr hr', h.pairing_two_right x y hr hr',
    h.pairing_two_right x y hr hr']
  simp only [pairing_single, overlap_self]
  rw [h.overlap_comm (x ⊔ y) x, h.overlap_of_le le_sup_left]
  ring

end Rank
end Filtrations
