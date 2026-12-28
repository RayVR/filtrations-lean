import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Metric cone identities

The hypotheses are the three metric cone rules for the information
construction. Completeness is unnecessary for the finite calculations.
The scalar identities only concern nonnegative scalars.
-/

noncomputable section

namespace Filtrations
variable {P : Type*} [MetricSpace P]

/-- Polarization at the apex. -/
def polar (o x y : P) : ℝ :=
  (dist x o ^ 2 + dist y o ^ 2 - dist x y ^ 2) / 2

/-- The metric, a sum and nonnegative dilations suffice for the comparison.
The sum need not be associative. -/
structure Cone (P : Type*) [MetricSpace P] where
  apex : P
  add : P → P → P
  scale : ℝ → P → P
  homogeneous : ∀ (r : ℝ), 0 ≤ r → ∀ x y, polar apex (scale r x) y = r * polar apex x y
  superadditive : ∀ x y z, polar apex x z + polar apex y z ≤ polar apex (add x y) z
  sum_bound : ∀ x y, dist (add x y) apex ^ 2 ≤
    dist x apex ^ 2 + dist y apex ^ 2 + 2 * polar apex x y

namespace Cone
variable (c : Cone P)

local notation "J" => polar c.apex
local infixl:65 " ⊞ " => c.add
local infixr:73 " •₊ " => c.scale

theorem symm (x y : P) : J x y = J y x := by
  unfold polar
  rw [dist_comm x y, add_comm]

theorem self (x : P) : J x x = dist x c.apex ^ 2 := by
  unfold polar
  rw [dist_self]
  ring

theorem self_nonneg (x : P) : 0 ≤ J x x := by rw [c.self]; exact sq_nonneg _

theorem at_apex (x : P) : J x c.apex = 0 := by
  unfold polar
  rw [dist_self]
  ring

theorem distance_formula (x y : P) : dist x y ^ 2 = J x x + J y y - 2*J x y := by
  rw [c.self, c.self]
  unfold polar
  ring

theorem twice_le (x y : P) : 2*J x y ≤ J x x + J y y := by
  linarith [c.distance_formula x y, sq_nonneg (dist x y)]

theorem eq_of_ge {x y : P} (h : J x x + J y y ≤ 2*J x y) : x = y := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linarith [c.distance_formula x y, sq_nonneg (dist x y)]

theorem super_right (x y z : P) : J z x + J z y ≤ J z (x ⊞ y) := by
  rw [c.symm z x, c.symm z y, c.symm z (x ⊞ y)]
  exact c.superadditive _ _ _

theorem scale_right {r : ℝ} (hr : 0 ≤ r) (x y : P) : J x (r •₊ y) = r * J x y := by
  rw [c.symm, c.homogeneous r hr, c.symm y x]

theorem scale_self {r : ℝ} (hr : 0 ≤ r) (x : P) : J (r •₊ x) (r •₊ x) = r^2 * J x x := by
  rw [c.homogeneous r hr, c.scale_right hr]
  ring

theorem sum_self (x y : P) :
    J (x ⊞ y) (x ⊞ y) = J x x + J y y + 2*J x y := by
  have hb := c.sum_bound x y
  rw [← c.self, ← c.self x, ← c.self y] at hb
  linarith [c.superadditive x y (x ⊞ y), c.super_right x y x, c.super_right x y y, c.symm y x]

theorem sum_left (x y : P) : J (x ⊞ y) x = J x x + J x y := by
  linarith [c.sum_self x y, c.super_right x y (x ⊞ y),
    c.superadditive x y x, c.superadditive x y y, c.symm y x]

theorem sum_right (x y : P) : J (x ⊞ y) y = J x y + J y y := by
  linarith [c.sum_self x y, c.sum_left x y, c.super_right x y (x ⊞ y), c.superadditive x y y]

theorem eq_add {s x y : P} (h : J s s + (J x x + J y y + 2*J x y) ≤ 2*(J s x + J s y)) :
    s = x ⊞ y := by
  apply c.eq_of_ge
  rw [c.sum_self]
  linarith [c.super_right x y s]

theorem comm (x y : P) : x ⊞ y = y ⊞ x := by
  apply c.eq_add
  rw [c.sum_self, c.sum_right, c.sum_left, c.symm y x]
  linarith

theorem add_apex (x : P) : x ⊞ c.apex = x := by
  apply c.eq_of_ge
  rw [c.sum_self, c.sum_left, c.at_apex, c.at_apex]
  linarith

theorem one_scale (x : P) : 1 •₊ x = x := by
  apply c.eq_of_ge
  rw [c.scale_self zero_le_one, c.homogeneous _ zero_le_one]
  linarith

theorem scale_add {r : ℝ} (hr : 0 ≤ r) (x y : P) :
    r •₊ (x ⊞ y) = (r •₊ x) ⊞ (r •₊ y) := by
  apply c.eq_add
  simp only [c.homogeneous _ hr, c.scale_right hr, c.sum_self, c.sum_left, c.sum_right]
  exact le_of_eq (by ring)

theorem add_scale {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (x : P) :
    (r •₊ x) ⊞ (s •₊ x) = (r+s) •₊ x := by
  symm
  apply c.eq_add
  simp only [c.homogeneous _ (add_nonneg hr hs), c.scale_right (add_nonneg hr hs),
    c.homogeneous _ hr, c.scale_right hr, c.homogeneous _ hs, c.scale_right hs]
  exact le_of_eq (by ring)

theorem scale_apex {r : ℝ} (hr : 0 ≤ r) : r •₊ c.apex = c.apex := by
  apply c.eq_of_ge
  rw [c.scale_self hr, c.at_apex, c.at_apex]
  linarith

end Cone
end Filtrations
