import Filtrations.Geometry.Interpolation

/-!
# Intermediate points for two observations

The intermediate point exists at one interior fraction precisely when
the meet accounts for the whole overlap. In that case every fraction works.
-/

noncomputable section

namespace Filtrations

variable {L : Type*} [Lattice L] [BoundedOrder L]

namespace Flag

/-- Hold the common part to weight one. Hold each private part to its own weight. -/
def blend (x y : L) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : Flag L :=
  (((single x).dilate u hu).join ((single y).dilate v hv)).join (single (x ⊓ y))

theorem dilate_single (x : L) {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    (single x).dilate u hu t = if t ≤ u then x else ⊥ := by
  simp only [dilate_apply, single_pos _ (div_pos ht hu), div_le_iff₀ hu, one_mul]

theorem blend_pos (x y : L) {u v t : ℝ} (hu : 0 < u) (hv : 0 < v) (ht : 0 < t) :
    blend x y hu hv t = (if t ≤ u then x else ⊥) ⊔ (if t ≤ v then y else ⊥) ⊔
      (if t ≤ 1 then x ⊓ y else ⊥) := by
  rw [blend, join_apply, join_apply, dilate_single x hu ht, dilate_single y hv ht,
    single_pos _ ht]

end Flag

namespace Rank

variable (h : Rank L)

theorem modularPair_of_between (x y : L) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hs : u + v = 1) {C : Flag L} (hc : h.Between (Flag.single x) (Flag.single y) C u v) :
    h.ModularPair x y := by
  have ht := (h.between_iff _ _ _ hu hv hs).mp hc
  apply (h.modularPair_iff x y).mpr
  refine ⟨C 1, ?_, ?_, ?_⟩
  · have h1 := ht.upper (half_pos hu) (add_pos hv (half_pos hu))
      (by linarith : u/2 + (v+u/2) = 1)
    rwa [Flag.dilate_single x hu (half_pos hu), Flag.dilate_single y hv (add_pos hv (half_pos hu)),
      if_pos (by linarith : u/2 ≤ u), if_neg (by linarith : ¬v+u/2 ≤ v), sup_bot_eq] at h1
  · have h2 := ht.upper (add_pos hu (half_pos hv)) (half_pos hv)
      (by linarith : u+v/2 + v/2 = 1)
    rwa [Flag.dilate_single x hu (add_pos hu (half_pos hv)), Flag.dilate_single y hv (half_pos hv),
      if_neg (by linarith : ¬u+v/2 ≤ u), if_pos (by linarith : v/2 ≤ v), bot_sup_eq] at h2
  · have hi := (ht u v hu hv).1
    rwa [Flag.dilate_single x hu hu, Flag.dilate_single y hv hv, if_pos le_rfl, if_pos le_rfl,
      hs] at hi

@[simp] theorem conditional_bot_left (y t : L) : h.conditional ⊥ y t = 0 := by
  simp only [conditional, bot_sup_eq]
  ring

@[simp] theorem conditional_bot_right (x t : L) : h.conditional x ⊥ t = 0 := by
  simp only [conditional, bot_sup_eq, sup_bot_eq]
  ring

theorem conditional_of_le_left {x t : L} (y : L) (hx : x ≤ t) : h.conditional x y t = 0 := by
  rw [conditional, sup_eq_right.mpr hx, sup_assoc, sup_eq_right.mpr (hx.trans le_sup_right)]
  ring

theorem conditional_of_le_right {y t : L} (x : L) (hy : y ≤ t) : h.conditional x y t = 0 := by
  rw [conditional, sup_eq_right.mpr hy, sup_assoc, sup_eq_right.mpr hy]
  ring

theorem between_blend (x y : L) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hs : u + v = 1) (hm : h.ModularPair x y) :
    h.Between (Flag.single x) (Flag.single y) (Flag.blend x y hu hv) u v := by
  apply (h.between_iff _ _ _ hu hv hs).mpr
  intro a b ha hb
  have hp := add_pos ha hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Flag.dilate_single x hu ha, Flag.dilate_single y hv hb, Flag.blend_pos x y hu hv hp]
    by_cases hax : a ≤ u
    · by_cases hby : b ≤ v
      · rw [if_pos hax, if_pos hby, if_pos (by linarith : a+b ≤ 1)]
        by_cases hx : a + b ≤ u
        · rw [if_pos hx]
          exact h.conditional_of_le_left y (le_sup_left.trans le_sup_left)
        rw [if_neg hx, bot_sup_eq]
        by_cases hy : a + b ≤ v
        · rw [if_pos hy]
          exact h.conditional_of_le_right x le_sup_left
        rw [if_neg hy, bot_sup_eq, h.conditional_of_common inf_le_left inf_le_right]
        exact sub_eq_zero.mpr hm
      · rw [if_neg hby, h.conditional_bot_right]
    · rw [if_neg hax, h.conditional_bot_left]
  · rw [Flag.dilate_single x hu ha, Flag.dilate_single y hv hb, Flag.blend_pos x y hu hv hp]
    apply sup_le
    · apply sup_le_sup
      · split
        · rw [if_pos (by linarith : a ≤ u)]
        · exact bot_le
      · split
        · rw [if_pos (by linarith : b ≤ v)]
        · exact bot_le
    · split
      · by_cases hax : a ≤ u
        · rw [if_pos hax]
          exact inf_le_left.trans le_sup_left
        · rw [if_pos (by linarith : b ≤ v)]
          exact inf_le_right.trans le_sup_right
      · exact bot_le
  · exact (((Flag.single x).dilate u hu).anti (le_add_of_nonneg_left ha.le)).trans
      (le_sup_left.trans le_sup_left)
  · exact (((Flag.single y).dilate v hv).anti (le_add_of_nonneg_right hb.le)).trans
      (le_sup_right.trans le_sup_left)

theorem between_single_iff (x y : L) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hs : u + v = 1) :
    (∃ C, h.Between (Flag.single x) (Flag.single y) C u v) ↔ h.ModularPair x y :=
  ⟨fun ⟨_, hc⟩ => h.modularPair_of_between x y hu hv hs hc,
    fun hm => ⟨_, h.between_blend x y hu hv hs hm⟩⟩

theorem midpoint_iff (x y : L) :
    (∃ C, h.Between (Flag.single x) (Flag.single y) C (1/2) (1/2)) ↔
      h (x ⊔ y) + h (x ⊓ y) = h x + h y := by
  rw [h.between_single_iff x y (by norm_num) (by norm_num) (by norm_num)]
  unfold ModularPair overlap
  constructor <;> intro hh <;> linarith

theorem exact_of_midpoints
    (hm : ∀ A B : Flag L, ∃ C, h.Between A B C (1/2) (1/2)) : ∀ x y, h.ModularPair x y :=
  fun x y => (h.between_single_iff x y (by norm_num) (by norm_num) (by norm_num)).mp (hm _ _)

end Rank
end Filtrations
