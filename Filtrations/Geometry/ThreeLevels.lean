import Filtrations.Geometry.TwoLevels

/-!
# Two and three observations with arbitrary positive cutoffs

The calculation allows two adjacent cutoffs to coincide. A layer of zero
width then disappears from every pairing.
-/

noncomputable section
open MeasureTheory

namespace Filtrations
variable {L : Type*} [Lattice L] [BoundedOrder L]

namespace Flag

def band (x y : L) {d r : ℝ} (hd : 0 < d) (hr : 0 < r) : Flag L :=
  ((single x).dilate d hd).join ((single y).dilate r hr)

def triple (x y z : L) {d r p : ℝ} (hd : 0 < d) (hr : 0 < r) (hp : 0 < p) : Flag L :=
  (band x y hd hr).join ((single z).dilate p hp)

theorem band_apply {x y : L} (hxy : x ≤ y) {d r t : ℝ}
    (hd : 0 < d) (hr : 0 < r) (ht : 0 < t) :
    band x y hd hr t = if t ≤ r then y else if t ≤ d then x else ⊥ := by
  rw [band,join_apply,dilate_single _ _ ht,dilate_single _ _ ht]
  split_ifs <;> simp [hxy]

end Flag

namespace Rank
open Quadrant

variable (h : Rank L) {x y z : L} {d r p : ℝ}

private theorem pairing_extend (A B : Flag L) (hr : 0 < r)
    (hxy : x ≤ y) (hA : ∀ t : ℝ, 0 < t → t ≤ r → A t = x) :
    h.pairing (A.join ((Flag.single y).dilate r hr)) B =
      h.pairing A B - r*h.pairing (Flag.single x) B + r*h.pairing (Flag.single y) B := by
  let X := (Flag.single x).dilate r hr
  let Y := (Flag.single y).dilate r hr
  have he : h.kernel (A.join Y) B =ᵐ[area]
      fun v => h.kernel A B v - h.kernel X B v + h.kernel Y B v := by
    filter_upwards [Quadrant.pos] with v hv
    simp only [kernel, Flag.join_apply, X,Y,Flag.dilate_single _ hr hv.1]
    by_cases ht : v.1 ≤ r
    · simp [ht, hA _ hv.1 ht, hxy]
    · simp [ht]
  rw [← h.pairing_dilate_left _ _ hr, ← h.pairing_dilate_left _ _ hr]
  unfold pairing
  erw [integral_congr_ae he, integral_add
    ((h.integrable_kernel A B).sub (h.integrable_kernel X B)) (h.integrable_kernel Y B),
    integral_sub (h.integrable_kernel A B) (h.integrable_kernel X B)]

theorem pairing_band (hxy : x ≤ y) (hd : 0 < d) (hr : 0 < r) (hrd : r ≤ d)
    (A : Flag L) : h.pairing (Flag.band x y hd hr) A =
      (d-r)*h.pairing (Flag.single x) A + r*h.pairing (Flag.single y) A := by
  rw [Flag.band, h.pairing_extend _ _ _ hxy, h.pairing_dilate_left]
  · ring
  intro t ht htr
  rw [Flag.dilate_single _ _ ht, if_pos (htr.trans hrd)]

theorem pairing_band_right (hxy : x ≤ y) (hd : 0 < d) (hr : 0 < r) (hrd : r ≤ d)
    (A : Flag L) : h.pairing A (Flag.band x y hd hr) =
      (d-r)*h.pairing A (Flag.single x) + r*h.pairing A (Flag.single y) := by
  rw [h.pairing_comm, h.pairing_band hxy hd hr hrd, h.pairing_comm (Flag.single x),
    h.pairing_comm (Flag.single y)]

theorem band_self (hxy : x ≤ y) (hd : 0 < d) (hr : 0 < r) (hrd : r ≤ d) :
    h.pairing (Flag.band x y hd hr) (Flag.band x y hd hr) =
      (d^2-r^2)*h x + r^2*h y := by
  simp only [h.pairing_band hxy hd hr hrd,h.pairing_band_right hxy hd hr hrd,
    h.pairing_single,h.overlap_self,h.overlap_of_le hxy]
  rw [h.overlap_comm y x, h.overlap_of_le hxy]
  ring

theorem pairing_triple (hxy : x ≤ y) (hyz : y ≤ z)
    (hd : 0 < d) (hr : 0 < r) (hp : 0 < p) (hrd : r ≤ d) (hpr : p ≤ r)
    (A : Flag L) : h.pairing (Flag.triple x y z hd hr hp) A =
      (d-r)*h.pairing (Flag.single x) A + (r-p)*h.pairing (Flag.single y) A +
        p*h.pairing (Flag.single z) A := by
  rw [Flag.triple, h.pairing_extend _ _ _ hyz, h.pairing_band hxy hd hr hrd]
  · ring
  intro t ht htp
  rw [Flag.band_apply hxy _ _ ht, if_pos (htp.trans hpr)]

theorem pairing_triple_right (hxy : x ≤ y) (hyz : y ≤ z)
    (hd : 0 < d) (hr : 0 < r) (hp : 0 < p) (hrd : r ≤ d) (hpr : p ≤ r)
    (A : Flag L) : h.pairing A (Flag.triple x y z hd hr hp) =
      (d-r)*h.pairing A (Flag.single x) + (r-p)*h.pairing A (Flag.single y) +
        p*h.pairing A (Flag.single z) := by
  rw [h.pairing_comm, h.pairing_triple hxy hyz hd hr hp hrd hpr,
    h.pairing_comm (Flag.single x),h.pairing_comm (Flag.single y),
    h.pairing_comm (Flag.single z)]

theorem triple_self (hxy : x ≤ y) (hyz : y ≤ z)
    (hd : 0 < d) (hr : 0 < r) (hp : 0 < p) (hrd : r ≤ d) (hpr : p ≤ r) :
    h.pairing (Flag.triple x y z hd hr hp) (Flag.triple x y z hd hr hp) =
      (d^2-r^2)*h x + (r^2-p^2)*h y + p^2*h z := by
  simp only [h.pairing_triple hxy hyz hd hr hp hrd hpr,
    h.pairing_triple_right hxy hyz hd hr hp hrd hpr,h.pairing_single,
    h.overlap_self,h.overlap_of_le hxy,h.overlap_of_le hyz,h.overlap_of_le (hxy.trans hyz)]
  rw [h.overlap_comm y x,h.overlap_comm z x,h.overlap_comm z y,
    h.overlap_of_le hxy,h.overlap_of_le hyz,h.overlap_of_le (hxy.trans hyz)]
  ring

theorem between_of_balance (A B C : Flag L) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hs : u+v=1) (he : u*h.square A C + v*h.square B C = u*v*h.square A B) :
    h.Between A B C u v := by
  rw [h.between_iff A B C hu hv hs]
  exact fun a b ha hb => (h.defect_zero_iff ..).mp
    ((h.weighted_equality_iff A B C hu hv hs).mp he a b ha hb)

end Rank
end Filtrations
