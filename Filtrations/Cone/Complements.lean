import Filtrations.Cone.Splitting

/-!
# Addition of complementary pairs

A pair sums to a multiple of z. A second pair sums to another multiple
of z. Two cross equalities suffice to add these pairs componentwise.
The proof does not cancel any summand.
-/

noncomputable section
namespace Filtrations.Cone

variable {P : Type*} [MetricSpace P] (c : Cone P)
local notation "J" => polar c.apex
local infixl:65 " ⊞ " => c.add
local infixr:73 " •₊ " => c.scale

theorem on_ray {a r z : P} {s : ℝ} (hs : 0 < s) (he : a ⊞ r = s •₊ z) :
    J a z + J r z = s * J z z := by
  have h1 := c.sum_left a r
  have h2 := c.sum_right a r
  have h3 := c.sum_self a r
  rw [he, c.homogeneous _ hs.le, c.symm z a] at h1
  rw [he, c.homogeneous _ hs.le, c.symm z r] at h2
  rw [he, c.scale_self hs.le] at h3
  apply mul_left_cancel₀ hs.ne'
  linarith

/-- If a pair splits a test, the equality persists after scaling the test. -/
theorem Splits.scale_test {c : Cone P} {x y z : P} (h : c.Splits x y z)
    {s : ℝ} (hs : 0 ≤ s) : c.Splits x y (c.scale s z) := by
  unfold Splits at *
  rw [c.scale_right hs, c.scale_right hs, c.scale_right hs, h, mul_add]

/-- The two cross tests use only one of the two possible diagonals. -/
theorem add_complements {a r b u z : P} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ha : a ⊞ r = s •₊ z) (hb : b ⊞ u = t •₊ z)
    (hx : c.Splits b u a) (hy : c.Splits a r u) :
    (a ⊞ b) ⊞ (r ⊞ u) = (s+t) •₊ z := by
  have har := c.on_ray hs ha
  have hbu := c.on_ray ht hb
  have he : a ⊞ (r ⊞ u) = (s •₊ z) ⊞ u := by rw [← hy.assoc, ha]
  have hf : (a ⊞ b) ⊞ u = a ⊞ (t •₊ z) := by
    rw [hx.rotate.swap.assoc, hb]
  have hz : J ((s •₊ z) ⊞ u) z = s * J z z + J u z := by
    have hh := c.sum_left (s •₊ z) u
    rw [c.scale_right hs.le, c.scale_self hs.le, c.homogeneous s hs.le, c.symm z u] at hh
    apply mul_left_cancel₀ hs.ne'
    linarith
  have hspl : c.Splits a (r ⊞ u) z := by
    apply le_antisymm _ (c.superadditive _ _ _)
    rw [he, hz]
    linarith [c.superadditive r u z]
  have hrz := hspl.scale_test ht.le
  have hc : J ((a ⊞ b) ⊞ u) (r ⊞ u) = J a (r ⊞ u) + t * J z (r ⊞ u) := by
    rw [hf]
    have hi := hrz.rotate
    unfold Splits at hi
    rw [hi, c.homogeneous t ht.le]
  have hcross := c.superadditive (a ⊞ b) u (r ⊞ u)
  rw [hc] at hcross
  have hd := c.sum_self a (r ⊞ u)
  rw [he, c.sum_self, c.scale_self hs.le, c.homogeneous _ hs.le] at hd
  have hu := c.sum_right b u
  rw [hb, c.homogeneous _ ht.le] at hu
  unfold Splits at hx hy hspl
  rw [hb, c.homogeneous _ ht.le] at hx
  rw [ha, c.homogeneous _ hs.le] at hy
  have hsr : J (r ⊞ u) z = J r z + J u z := by
    rw [he, hz] at hspl
    linarith
  have hu' := c.sum_self b u
  rw [hb, c.scale_self ht.le] at hu'
  have hn : J ((a ⊞ b) ⊞ (r ⊞ u)) ((a ⊞ b) ⊞ (r ⊞ u)) ≤ (s+t)^2 * J z z := by
    rw [c.sum_self, c.sum_self a b]
    rw [c.symm u (r ⊞ u), c.sum_right r u, c.symm z (r ⊞ u)] at hcross
    rw [c.symm z a, c.symm b a, c.symm u a] at hx
    rw [hsr, c.symm u z] at hcross
    linarith [congrArg (fun k => t*k) har]
  have htest : (s+t)*J z z ≤ J ((a ⊞ b) ⊞ (r ⊞ u)) z := by
    linarith [c.superadditive a b z, c.superadditive r u z,
      c.superadditive (a ⊞ b) (r ⊞ u) z]
  apply c.eq_of_ge
  rw [c.scale_self (add_pos hs ht).le, c.scale_right (add_pos hs ht).le]
  linarith [mul_le_mul_of_nonneg_left htest (add_pos hs ht).le]

end Filtrations.Cone
