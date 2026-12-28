import Filtrations.Cone.Basic

/-!
# Exactness on a triple

If a pairing distributes over one sum, the same equality holds in the
other two orders. Only such triples permit the reassociation used below.
-/

noncomputable section
namespace Filtrations.Cone

variable {P : Type*} [MetricSpace P] (c : Cone P)
local notation "J" => polar c.apex
local infixl:65 " ⊞ " => c.add
local infixr:73 " •₊ " => c.scale

def Splits (x y z : P) : Prop := J (x ⊞ y) z = J x z + J y z

private theorem complete_scale (x y : P) {r : ℝ} (hr : 1 ≤ r) :
    (r •₊ x) ⊞ y ⊞ ((r-1) •₊ y) = r •₊ (x ⊞ y) := by
  have hr0 : 0 ≤ r := by linarith
  have hr1 := sub_nonneg.mpr hr
  symm
  apply c.eq_add
  have hb := c.super_right (r •₊ x) y (r •₊ (x ⊞ y))
  simp only [c.homogeneous _ hr0, c.scale_right hr0, c.homogeneous _ hr1, c.scale_right hr1,
    c.sum_self, c.sum_left, c.sum_right] at hb ⊢
  linarith

namespace Splits

variable {c} {x y z : P} (h : c.Splits x y z)
include h

theorem swap : c.Splits y x z := by
  unfold Splits at *
  rw [c.comm, h, add_comm]

theorem scale_first {r : ℝ} (hr : 1 ≤ r) : c.Splits (r •₊ x) y z := by
  apply le_antisymm _ (c.superadditive _ _ _)
  have hu := c.superadditive ((r •₊ x) ⊞ y) ((r-1) •₊ y) z
  unfold Splits at h
  rw [c.complete_scale _ _ hr, c.homogeneous r (by linarith), h,
    c.homogeneous (r-1) (by linarith)] at hu
  rw [c.homogeneous r (by linarith)]
  linarith

private theorem rotated_bound {r : ℝ} (hr : 1 ≤ r) :
    2*r*(J (x ⊞ z) y - J x y - J z y) ≤ J y y := by
  have hr0 : 0 ≤ r := by linarith
  have he := h.scale_first hr
  unfold Splits at he
  let s := x ⊞ z
  let t := ((r •₊ x) ⊞ y) ⊞ (r •₊ z)
  have hn : J t t = r^2 * J s s + 2*r*(J x y + J z y) + J y y := by
    unfold s t
    rw [c.sum_self, c.scale_right hr0 ((r •₊ x) ⊞ y) z, he, c.sum_self, c.sum_self, c.scale_self hr0,
      c.scale_self hr0, c.homogeneous r hr0 x y, c.homogeneous r hr0 x z, c.symm y z]
    ring
  have hb : r*J s s + J s y ≤ J t s := by
    have h1 := c.superadditive ((r •₊ x) ⊞ y) (r •₊ z) s
    have h2 := c.superadditive (r •₊ x) y s
    rw [c.homogeneous _ hr0] at h1 h2
    have hs : J s s = J x s + J z s := by
      unfold s
      rw [c.symm x (x ⊞ z), c.symm z (x ⊞ z), c.sum_left, c.sum_right, c.sum_self]
      ring
    unfold t
    linarith [congrArg (fun a => r*a) hs, c.symm s y]
  have hh := c.twice_le t (r •₊ s)
  rw [c.scale_right hr0, c.scale_self hr0, hn] at hh
  change 2*r*(J s y - J x y - J z y) ≤ J y y
  linarith [mul_le_mul_of_nonneg_left hb hr0]

theorem rotate : c.Splits x z y := by
  apply le_antisymm _ (c.superadditive _ _ _)
  by_contra! hn
  have hp : 0 < 2*(J (x ⊞ z) y - J x y - J z y) := by linarith
  obtain ⟨r, hr⟩ := exists_gt (max 1 (J y y / (2*(J (x ⊞ z) y - J x y - J z y))))
  have hh := (div_lt_iff₀ hp).mp ((le_max_right ..).trans_lt hr)
  linarith [h.rotated_bound ((le_max_left ..).trans hr.le)]

theorem assoc : (x ⊞ y) ⊞ z = x ⊞ (y ⊞ z) := by
  have hy := h.swap.rotate
  unfold Splits at h hy
  apply c.eq_add
  have h1 := c.superadditive (x ⊞ y) z x
  have h2 := c.super_right y z ((x ⊞ y) ⊞ z)
  have h3 := c.superadditive (x ⊞ y) z y
  rw [c.sum_left] at h1
  rw [c.sum_right] at h3
  rw [c.sum_right] at h2
  rw [c.sum_self, c.sum_self, h, c.sum_self y z, c.symm x (y ⊞ z), hy, c.symm y x]
  linarith [c.symm z x, c.symm z y]

end Splits
end Filtrations.Cone
