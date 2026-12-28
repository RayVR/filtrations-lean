import Filtrations.Lattice.Flag
import Filtrations.Geometry.Quadrant

/-!
# Pairing of two flags

The pairing integrates rank overlap over two independent thresholds.
The diagonal identity below uses the two open halves of the quadrant.
-/

noncomputable section
open MeasureTheory Set Filter

namespace Filtrations.Rank

open Quadrant

variable {L : Type*} [Lattice L] [BoundedOrder L] (h : Rank L)

/-- Overlap of two levels at separate thresholds. -/
def kernel (A B : Flag L) (p : ℝ × ℝ) : ℝ := h.overlap (A p.1) (B p.2)

/-- Integrated overlap of two filtrations. -/
def pairing (A B : Flag L) : ℝ := ∫ p, h.kernel A B p ∂area

/-- The square of the candidate distance. -/
def square (A B : Flag L) : ℝ := h.pairing A A + h.pairing B B - 2 * h.pairing A B

/-- The square root of the integrated rank difference. -/
def distance (A B : Flag L) : ℝ := Real.sqrt (h.square A B)

/-- The first variation of rank along a diagonal of the quadrant. -/
def mass (A : Flag L) (p : ℝ × ℝ) : ℝ := h (A (p.1 + p.2))

theorem pairing_comm (A B : Flag L) : h.pairing A B = h.pairing B A := by
  unfold pairing
  rw [← integral_swap (h.kernel B A)]
  exact integral_congr_ae (Eventually.of_forall fun p => h.overlap_comm (A p.1) (B p.2))

theorem square_comm (A B : Flag L) : h.square A B = h.square B A := by
  unfold square
  rw [h.pairing_comm A B, add_comm (h.pairing A A)]

@[simp] theorem square_self (A : Flag L) : h.square A A = 0 := by
  unfold square
  ring

private theorem kernel_bound (x y : L) : |h.overlap x y| ≤ h ⊤ := by
  rw [abs_of_nonneg (h.overlap_nonneg x y)]
  exact (h.overlap_le_left x y).trans (h.mono le_top)

theorem integrable_kernel (A B : Flag L) : Integrable (h.kernel A B) area := by
  obtain ⟨r, hr⟩ := A.ends
  obtain ⟨s, hs⟩ := B.ends
  refine integrable_box (r := r) (s := s)
    (A.measurable_pair B h.overlap measurable_fst measurable_snd) (fun _ => h.kernel_bound _ _) ?_
  rintro p _ _ (hp | hp)
  · rw [kernel, hr _ hp, h.overlap_bot_left]
  · rw [kernel, hs _ hp, h.overlap_bot_right]

theorem integrable_upper (A B : Flag L) :
    Integrable (fun p : ℝ × ℝ => h.kernel A B (p.1, p.1 + p.2)) area := by
  obtain ⟨s, hs⟩ := B.ends
  refine integrable_box (r := s) (s := s)
    (A.measurable_pair B h.overlap measurable_fst (measurable_fst.add measurable_snd))
    (fun _ => h.kernel_bound _ _) ?_
  intro p ha hb hp
  rw [kernel, hs (p.1 + p.2) (by rcases hp with hp | hp <;> linarith), h.overlap_bot_right]

theorem integrable_lower (A B : Flag L) :
    Integrable (fun p : ℝ × ℝ => h.kernel A B (p.1 + p.2, p.2)) area := by
  obtain ⟨s, hs⟩ := A.ends
  refine integrable_box (r := s) (s := s)
    (A.measurable_pair B h.overlap (measurable_fst.add measurable_snd) measurable_snd)
    (fun _ => h.kernel_bound _ _) ?_
  intro p ha hb hp
  rw [kernel, hs (p.1 + p.2) (by rcases hp with hp | hp <;> linarith), h.overlap_bot_left]

theorem integrable_mass (A : Flag L) : Integrable (h.mass A) area := by
  refine (h.integrable_lower A A).congr ?_
  filter_upwards [Quadrant.pos] with p hp
  exact h.overlap_of_le (A.anti (le_add_of_nonneg_left hp.1.le))

theorem pairing_split (A B : Flag L) :
    h.pairing A B = (∫ p, h.kernel A B (p.1, p.1 + p.2) ∂area) +
      ∫ p, h.kernel A B (p.1 + p.2, p.2) ∂area :=
  Quadrant.split (h.integrable_kernel A B) (h.integrable_upper A B) (h.integrable_lower A B)

theorem pairing_self (A : Flag L) : h.pairing A A = 2 * ∫ p, h.mass A p ∂area := by
  rw [h.pairing_split, two_mul]
  congr 1
  · apply integral_congr_ae
    filter_upwards [Quadrant.pos] with p hp
    change h.overlap (A p.1) (A (p.1 + p.2)) = h (A (p.1 + p.2))
    rw [h.overlap_comm, h.overlap_of_le (A.anti (le_add_of_nonneg_right hp.2.le))]
  · apply integral_congr_ae
    filter_upwards [Quadrant.pos] with p hp
    exact h.overlap_of_le (A.anti (le_add_of_nonneg_left hp.1.le))

theorem pairing_dilate_left (A B : Flag L) {c : ℝ} (hc : 0 < c) :
    h.pairing (A.dilate c hc) B = c * h.pairing A B := by
  unfold pairing
  rw [integral_prod _ (h.integrable_kernel _ _), integral_prod _ (h.integrable_kernel _ _)]
  exact integral_ray_div (fun a => ∫ b, h.kernel A B (a, b) ∂ray) hc

theorem pairing_dilate_right (A B : Flag L) {c : ℝ} (hc : 0 < c) :
    h.pairing A (B.dilate c hc) = c * h.pairing A B := by
  rw [h.pairing_comm, h.pairing_dilate_left, h.pairing_comm B A]

theorem pairing_single (x y : L) :
    h.pairing (Flag.single x) (Flag.single y) = h.overlap x y := by
  let s := Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1
  have m : area s = 1 := by
    have hm : ray (Ioc 0 1) = 1 := by
      rw [ray, Measure.restrict_apply measurableSet_Ioc,
        inter_eq_self_of_subset_left (show Ioc (0 : ℝ) 1 ⊆ Ioi 0 from fun _ h => h.1)]
      simp [Real.volume_Ioc]
    rw [area, Measure.prod_prod, hm, one_mul]
  have he : h.kernel (Flag.single x) (Flag.single y) =ᵐ[area]
      s.indicator (fun _ => h.overlap x y) := by
    filter_upwards [Quadrant.pos] with p hp
    rw [kernel, Flag.single_pos x hp.1, Flag.single_pos y hp.2]
    by_cases ha : p.1 ≤ 1 <;> by_cases hb : p.2 ≤ 1 <;>
      simp [s, Set.indicator, ha, hb, hp.1, hp.2]
  rw [pairing, integral_congr_ae he, integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc),
    setIntegral_const, Measure.real, m]
  simp

theorem square_single (x y : L) :
    h.square (Flag.single x) (Flag.single y) = h.residual x y + h.residual y x := by
  simp only [square, h.pairing_single, h.overlap_self]
  unfold overlap residual
  rw [sup_comm y x]
  ring

end Filtrations.Rank
