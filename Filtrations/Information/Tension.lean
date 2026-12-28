import Filtrations.Geometry.TwoLevels
import Filtrations.Geometry.FourSquares

/-!
# A two-level approximation to an optimal midpoint

Every candidate flag has a two-level competitor with at most twice its
quadratic excess. The proof compares four disjoint squares of thresholds.
All results in this file concern a single copy of the data.
-/

noncomputable section
open MeasureTheory

namespace Filtrations.Rank

variable {L : Type*} [Lattice L] [BoundedOrder L] (h : Rank L)

/-- Mean squared distance to the endpoints minus one quarter of their squared distance. -/
def excess (x y : L) (C : Flag L) : ℝ :=
  1/2 * h.square (Flag.single x) C + 1/2 * h.square (Flag.single y) C -
    1/2 * (1/2) * h.square (Flag.single x) (Flag.single y)

/-- The sum of the three coordinates in the region of tension. -/
def tension (x y t : L) : ℝ :=
  h.conditional t x y + h.conditional t y x + h.conditional x y t

/-- Charge also for randomness outside the two observations. -/
def cost (x y t : L) : ℝ :=
  h.residual t x + h.residual t y + h.conditional x y t + 2*h.residual t (x ⊔ y)

theorem cost_eq (x y t : L) :
    h.cost x y t = h.tension x y t + 4*h.residual t (x ⊔ y) := by
  unfold cost tension conditional residual
  rw [sup_comm y x, sup_assoc t x y, sup_assoc t y x, sup_comm y x]
  ring

theorem cost_nonneg (x y t : L) : 0 ≤ h.cost x y t := by
  rw [h.cost_eq, tension]
  exact add_nonneg (add_nonneg (add_nonneg (h.conditional_nonneg _ _ _)
    (h.conditional_nonneg _ _ _)) (h.conditional_nonneg _ _ _))
    (mul_nonneg (by norm_num) (h.residual_nonneg _ _))

/-- The two-level flag first records all three variables and then keeps t alone. -/
theorem excess_two (x y t : L) :
    h.excess x y (Flag.two t (x ⊔ y) (by norm_num : (0:ℝ) < 1/2)) = h.cost x y t / 4 := by
  have half : (1:ℝ)/2 ≤ 1 := by norm_num
  have hx : x ≤ t ⊔ (x ⊔ y) := le_sup_left.trans le_sup_right
  have hy : y ≤ t ⊔ (x ⊔ y) := le_sup_right.trans le_sup_right
  simp only [excess, square, h.pairing_two_self _ _ _ half, h.pairing_two_right _ _ _ half,
    pairing_single, overlap_self, h.overlap_of_le hx, h.overlap_of_le hy]
  unfold overlap cost residual conditional
  rw [sup_comm x t, sup_comm y t, sup_comm (x ⊔ y) t]
  ring

theorem residual_mono {t u : L} (x : L) (htu : t ≤ u) :
    h.residual t x ≤ h.residual u x :=
  sub_le_sub_right (h.mono (sup_le_sup_right htu x)) (h x)

private theorem first_terms (A B C : Flag L) (a b : ℝ) :
    h.conditional (A a) (B b) (C (a+b)) + h.residual (C (a+b)) (A a ⊔ B b) ≤
      h.defect A B C (a,b) := by
  dsimp only [defect]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (h.residual_nonneg _ _))
    (h.residual_nonneg _ _)

private theorem second_term (A B C : Flag L) (a b : ℝ) :
    h.residual (C (a+b)) (A a ⊔ B b) ≤ h.defect A B C (a,b) :=
  (le_add_of_nonneg_left (h.conditional_nonneg _ _ _)).trans (h.first_terms A B C a b)

private theorem four_bounds (x y : L) (C : Flag L) (a b : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1/4) (hb : 0 < b) (hb' : b ≤ 1/4) :
    let A := (Flag.single x).dilate (1/2) (by norm_num)
    let B := (Flag.single y).dilate (1/2) (by norm_num)
    h.cost x y (C (1/2+a+b)) ≤ h.defect A B C (a,b) +
      h.defect A B C (1/4+a,1/4+b) + h.defect A B C (1/2+a,b) + h.defect A B C (a,1/2+b) := by
  let A := (Flag.single x).dilate (1/2) (by norm_num)
  let B := (Flag.single y).dilate (1/2) (by norm_num)
  have ax : A a = x := by rw [Flag.dilate_single _ _ ha, if_pos (by linarith)]
  have by' : B b = y := by rw [Flag.dilate_single _ _ hb, if_pos (by linarith)]
  have ax' : A (1/4+a) = x := by
    rw [Flag.dilate_single _ _ (by linarith : 0 < 1/4+a), if_pos (by linarith)]
  have by'' : B (1/4+b) = y := by
    rw [Flag.dilate_single _ _ (by linarith : 0 < 1/4+b), if_pos (by linarith)]
  have ax0 : A (1/2+a) = ⊥ := by
    rw [Flag.dilate_single _ _ (by linarith : 0 < 1/2+a), if_neg (by linarith)]
  have by0 : B (1/2+b) = ⊥ := by
    rw [Flag.dilate_single _ _ (by linarith : 0 < 1/2+b), if_neg (by linarith)]
  have h1 := h.second_term A B C a b
  have h2 := h.first_terms A B C (1/4+a) (1/4+b)
  have h3 := h.second_term A B C (1/2+a) b
  have h4 := h.second_term A B C a (1/2+b)
  rw [ax, by'] at h1
  rw [ax', by'', show 1/4+a+(1/4+b) = 1/2+a+b by ring] at h2
  rw [ax0, by', bot_sup_eq] at h3
  rw [ax, by0, sup_bot_eq, show a+(1/2+b) = 1/2+a+b by ring] at h4
  have h5 := h.residual_mono (x ⊔ y) (C.anti (by linarith : a+b ≤ 1/2+a+b))
  change h.cost x y _ ≤ h.defect A B C _ + h.defect A B C _ + h.defect A B C _ +
    h.defect A B C _
  unfold cost
  linarith

/-- Only levels in the upper half of the unit interval enter this lower bound. -/
theorem excess_lower (x y : L) (C : Flag L) {k : ℝ}
    (hk : ∀ s : ℝ, 1/2 < s → s ≤ 1 → k ≤ h.cost x y (C s)) :
    k/8 ≤ h.excess x y C := by
  let A := (Flag.single x).dilate (1/2) (by norm_num)
  let B := (Flag.single y).dilate (1/2) (by norm_num)
  have hi := Quadrant.four_squares (h.integrable_defect A B C) (h.defect_nonneg A B C)
    (k := k) (fun a b ha ha' hb hb' =>
      (hk (1/2+a+b) (by linarith) (by linarith)).trans (h.four_bounds x y C a b ha ha' hb hb'))
  have he : h.excess x y C = 2 * ∫ p, h.defect A B C p ∂Quadrant.area :=
    h.weighted_identity (Flag.single x) (Flag.single y) C
      (u := 1/2) (v := 1/2) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- A lower bound for every auxiliary gives a lower bound for every flag. -/
theorem tension_lower (x y : L) (C : Flag L) {k : ℝ} (hk : ∀ t, k ≤ h.tension x y t) :
    k/8 ≤ h.excess x y C := by
  apply h.excess_lower
  intro s _ _
  rw [h.cost_eq]
  exact (hk _).trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (h.residual_nonneg _ _)))

/-- Select an actual level of the proposed flag to obtain the two-level competitor. -/
theorem two_level_approximation [Finite L] (x y : L) (C : Flag L) :
    ∃ s ∈ Set.Ioc (1/2 : ℝ) 1,
      h.excess x y (Flag.two (C s) (x ⊔ y) (by norm_num : (0:ℝ) < 1/2)) ≤ 2*h.excess x y C := by
  classical
  let S := C.level '' Set.Ioc (1/2 : ℝ) 1
  let F := (Set.toFinite S).toFinset
  have hn : F.Nonempty := ⟨C 1, (Set.Finite.mem_toFinset _).mpr
    ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩⟩
  obtain ⟨t, ht, hmin⟩ := F.exists_min_image (h.cost x y) hn
  obtain ⟨s, hs, rfl⟩ := (Set.Finite.mem_toFinset _).mp ht
  refine ⟨s, hs, ?_⟩
  rw [h.excess_two]
  have hlo := h.excess_lower x y C (k := h.cost x y (C s)) fun r hr hr' =>
    hmin _ ((Set.Finite.mem_toFinset _).mpr ⟨r, ⟨hr,hr'⟩, rfl⟩)
  linarith

end Filtrations.Rank
