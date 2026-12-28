import Filtrations.Cone.Basic
import Filtrations.Lattice.Rank

/-!
# From ranks to points

A point for each observation has the right squared norm. A refinement
pairs with a coarser observation at least at its rank. These two conditions
give one side of the comparison. The other side requires an extra witness.
-/

noncomputable section
namespace Filtrations

variable {L P : Type*} [Lattice L] [OrderBot L] [MetricSpace P]

/-- A map with the norm and refinement inequalities. -/
structure Representation (h : Rank L) (c : Cone P) where
  point : L → P
  norm : ∀ x, polar c.apex (point x) (point x) = h x
  nested : ∀ {x y}, x ≤ y → h x ≤ polar c.apex (point x) (point y)

namespace Representation

variable {h : Rank L} {c : Cone P} (f : Representation h c)
local notation "J" => polar c.apex
local notation "F" => f.point
local infixl:65 " ⊞ " => c.add
local infixr:73 " •₊ " => c.scale

theorem dist_nested {x y : L} (hxy : x ≤ y) :
    dist (F x) (F y) ^ 2 ≤ h y - h x := by
  rw [c.distance_formula, f.norm, f.norm]
  linarith [f.nested hxy]

theorem sum_joint (x y : L) :
    h x + h y ≤ J (F x ⊞ F y) (F (x ⊔ y)) :=
  le_trans (add_le_add (f.nested le_sup_left) (f.nested le_sup_right))
    (c.superadditive _ _ _)

/-- Half the overlap is a lower bound. No complements enter the proof. -/
theorem twice_ge_overlap (x y : L) : h.overlap x y ≤ 2 * J (F x) (F y) := by
  have ht := c.twice_le (F x ⊞ F y) (F (x ⊔ y))
  rw [c.sum_self, f.norm, f.norm, f.norm] at ht
  unfold Rank.overlap
  linarith [f.sum_joint x y]

theorem nonneg (x y : L) : 0 ≤ J (F x) (F y) := by
  linarith [h.overlap_nonneg x y, f.twice_ge_overlap x y]

/-- Comparison against every positive multiple of the joint observation. -/
theorem quadratic (x y : L) {a : ℝ} (ha : 0 ≤ a) :
    2 * a * (h x + h y) ≤ h x + h y + 2 * J (F x) (F y) + a^2*h (x ⊔ y) := by
  have ht := c.twice_le (F x ⊞ F y) (a •₊ F (x ⊔ y))
  rw [c.scale_right ha, c.sum_self, c.scale_self ha, f.norm, f.norm, f.norm] at ht
  linarith [mul_le_mul_of_nonneg_left (f.sum_joint x y) ha]

/-- The optimal scalar improves the half-overlap bound. This form
also covers zero joint rank. -/
theorem sharp_lower (x y : L) :
    h.overlap x y * (h (x ⊔ y) + h.overlap x y) ≤
      2 * h (x ⊔ y) * J (F x) (F y) := by
  rcases (h.nonneg (x ⊔ y)).eq_or_lt with hz | hz
  · have hx := h.mono (le_sup_left : x ≤ x ⊔ y)
    have hy := h.mono (le_sup_right : y ≤ x ⊔ y)
    unfold Rank.overlap
    rw [show h x = 0 by linarith [h.nonneg x], show h y = 0 by linarith [h.nonneg y], ← hz]
    ring_nf
    exact le_rfl
  have ht := f.quadratic x y (div_nonneg (add_nonneg (h.nonneg x) (h.nonneg y)) hz.le)
  have hb := mul_le_mul_of_nonneg_right ht hz.le
  set s := h x + h y
  set t := h (x ⊔ y)
  rw [show 2 * (s / t) * s * t = 2*s^2 by field_simp; ring,
    add_mul, show (s / t)^2 * t * t = s^2 by field_simp; ring] at hb
  unfold Rank.overlap
  change (s-t) * (t + (s-t)) ≤ 2*t*J (F x) (F y)
  linarith

/-- A complement for y in the joint observation must retain enough of x. -/
def Witness (x y : L) : Prop :=
  ∃ u, F y ⊞ u = F (x ⊔ y) ∧ h.residual x y ≤ J (F x) u

/-- A complement also bounds the pairing with the joint observation
when the finer point splits into the coarser point and an orthogonal part. -/
def OrthogonalExtension (x y : L) : Prop :=
  ∃ v, F x ⊞ v = F y ∧ J (F x) v = 0

theorem exact_nested {x y : L} (he : f.OrthogonalExtension x y) :
    J (F x) (F y) = h x := by
  obtain ⟨v,hv,ho⟩ := he
  rw [← hv, c.symm, c.sum_left, f.norm, ho, add_zero]

theorem upper {x y : L} (he : f.OrthogonalExtension x (x ⊔ y)) (hu : f.Witness x y) :
    J (F x) (F y) ≤ h.overlap x y := by
  obtain ⟨u,hu,hr⟩ := hu
  have ht := c.super_right (F y) u (F x)
  rw [hu, f.exact_nested he] at ht
  unfold Rank.residual at hr
  unfold Rank.overlap
  linarith

theorem dist_lower {x y : L} (he : f.OrthogonalExtension x (x ⊔ y)) (hu : f.Witness x y) :
    h.residual x y + h.residual y x ≤ dist (F x) (F y) ^ 2 := by
  have ht := f.upper he hu
  rw [c.distance_formula, f.norm, f.norm]
  unfold Rank.overlap at ht
  unfold Rank.residual
  rw [sup_comm y x]
  linarith

theorem dist_upper (x y : L) :
    dist (F x) (F y) ^ 2 ≤ 2 * (h.residual x y + h.residual y x) := by
  have hx := f.dist_nested (le_sup_left : x ≤ x ⊔ y)
  have hy := f.dist_nested (le_sup_right : y ≤ x ⊔ y)
  have ht := dist_triangle (F x) (F (x ⊔ y)) (F y)
  rw [dist_comm (F (x ⊔ y)) (F y)] at ht
  unfold Rank.residual
  rw [sup_comm y x]
  nlinarith [sq_nonneg (dist (F x) (F (x ⊔ y)) - dist (F y) (F (x ⊔ y))),
    dist_nonneg (x := F x) (y := F y)]

/-- On an exact pair, extension above the common part gives the lower
bound needed for equality. The remainder must pair nonnegatively with y. -/
theorem exact_of_common {x y : L} (hm : h.ModularPair x y)
    (he : f.OrthogonalExtension x (x ⊔ y)) (hu : f.Witness x y)
    (ht : ∃ v, F (x ⊓ y) ⊞ v = F x ∧ 0 ≤ J v (F y)) :
    J (F x) (F y) = h.overlap x y := by
  refine le_antisymm (f.upper he hu) ?_
  obtain ⟨v,hv,hp⟩ := ht
  rw [show h.overlap x y = _ from hm, ← hv]
  exact le_trans (le_add_of_le_of_nonneg (f.nested inf_le_right) hp) (c.superadditive _ _ _)

end Representation
end Filtrations
