import Filtrations.Geometry.Defect

/-!
# The metric of a submodular rank

A rank determines an actual metric on flags. A different rank on the
same lattice may give a different metric, so the instance is local.
-/

noncomputable section
namespace Filtrations.Rank

variable {L : Type*} [Lattice L] [BoundedOrder L] (h : Rank L)

theorem distance_nonneg (A B : Flag L) : 0 ≤ h.distance A B := Real.sqrt_nonneg _

theorem distance_comm (A B : Flag L) : h.distance A B = h.distance B A := by
  rw [distance, distance, h.square_comm]

@[simp] theorem distance_self (A : Flag L) : h.distance A A = 0 := by
  simp [distance]

theorem square_nonneg (A B : Flag L) : 0 ≤ h.square A B := by
  have hn := h.weighted_inequality A A B (u := 1/2) (v := 1/2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [h.square_self] at hn
  linarith

@[simp] theorem distance_sq (A B : Flag L) : h.distance A B ^ 2 = h.square A B :=
  Real.sq_sqrt (h.square_nonneg A B)

private theorem below_of_zero {A B : Flag L} (hz : h.square A B = 0)
    {t : ℝ} (ht : 0 < t) : B t ≤ A t := by
  have he := (h.weighted_equality_iff A A B (u := 1/2) (v := 1/2)
    (by norm_num) (by norm_num) (by norm_num)).mp (by rw [h.square_self, hz]; ring)
  have h0 := he (t/2) (t/2) (half_pos ht) (half_pos ht)
  rw [h.defect_zero_iff] at h0
  have hl := h0.2.1
  simpa only [add_halves, Flag.dilate_apply, show t/2 / (1/2) = t by ring, sup_idem] using hl

@[simp] theorem square_zero_iff {A B : Flag L} : h.square A B = 0 ↔ A = B := by
  refine ⟨fun hz => Flag.eq_of_pos fun t ht => le_antisymm ?_ ?_, by rintro rfl; simp⟩
  · exact h.below_of_zero ((h.square_comm B A).trans hz) ht
  · exact h.below_of_zero hz ht

@[simp] theorem distance_zero_iff {A B : Flag L} : h.distance A B = 0 ↔ A = B :=
  (Real.sqrt_eq_zero (h.square_nonneg A B)).trans h.square_zero_iff

private theorem optimize {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 ≤ z)
    (bound : ∀ u v : ℝ, 0 < u → 0 < v → u + v = 1 →
      u * v * z^2 ≤ u * x^2 + v * y^2) : z ≤ x + y := by
  have hsum := add_pos hx hy
  have hv := bound (y / (x+y)) (x / (x+y)) (div_pos hy hsum) (div_pos hx hsum)
    (by rw [← add_div, add_comm y x, div_self hsum.ne'])
  apply (sq_le_sq₀ hz hsum.le).mp
  apply le_of_mul_le_mul_left _ (mul_pos hx hy)
  calc
    x*y*z^2 = (y/(x+y) * (x/(x+y)) * z^2) * (x+y)^2 := by field_simp; ring
    _ ≤ (y/(x+y)*x^2 + x/(x+y)*y^2) * (x+y)^2 :=
      mul_le_mul_of_nonneg_right hv (sq_nonneg _)
    _ = x*y*(x+y)^2 := by field_simp; ring

theorem distance_triangle (A B C : Flag L) :
    h.distance A C ≤ h.distance A B + h.distance B C := by
  by_cases hab : A = B
  · subst B; simp
  by_cases hbc : B = C
  · subst C; simp
  have hx := lt_of_le_of_ne (h.distance_nonneg A B) (Ne.symm (h.distance_zero_iff.not.mpr hab))
  have hy := lt_of_le_of_ne (h.distance_nonneg B C) (Ne.symm (h.distance_zero_iff.not.mpr hbc))
  apply optimize hx hy (h.distance_nonneg A C)
  intro u v hu hv hs
  rw [h.distance_sq, h.distance_sq, h.distance_sq, h.square_comm B C]
  exact h.weighted_inequality A C B hu hv hs

/-- The metric associated with a specified rank. -/
def metric : MetricSpace (Flag L) where
  dist := h.distance
  dist_self := h.distance_self
  dist_comm := h.distance_comm
  dist_triangle := h.distance_triangle
  eq_of_dist_eq_zero := h.distance_zero_iff.mp

end Filtrations.Rank
