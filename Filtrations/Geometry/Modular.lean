import Filtrations.Geometry.Midpoint
import Filtrations.Lattice.Convolution

/-!
# A sufficient test for the existence of a segment

Only pairs of levels from opposite flags need to be modular. Exactness on
unrelated lattice elements is unnecessary.
-/

noncomputable section
namespace Filtrations.Rank

variable {L : Type*} [Lattice L] [BoundedOrder L] (h : Rank L)

theorem conditional_of_modular {x y t : L} (hm : h.ModularPair x y) (hl : x ⊓ y ≤ t)
    (hu : t ≤ x ⊓ t ⊔ y ⊓ t) : h.conditional x y t = 0 := by
  have ht : t ≤ x ⊔ y := hu.trans (sup_le_sup inf_le_left inf_le_left)
  have hl' : x ⊓ y ≤ (x ⊓ t) ⊓ (y ⊓ t) :=
    le_inf (le_inf inf_le_left hl) (le_inf inf_le_right hl)
  have h1 := h.submod (x ⊓ t) (y ⊓ t)
  have h2 := h.mono hl'
  have h3 := h.mono hu
  apply le_antisymm _ (h.conditional_nonneg x y t)
  unfold conditional
  rw [sup_eq_left.mpr ht]
  unfold ModularPair overlap at hm
  linarith [h.submod x t, h.submod y t]

variable [Fintype L]

theorem splits_convolution (A B : Flag L)
    (hm : ∀ a b : ℝ, 0 < a → 0 < b → h.ModularPair (A a) (B b)) :
    h.Splits A B (A.convolution B) := by
  intro a b ha hb
  have hp := add_pos ha hb
  have hu := A.convolution_split B hp
  exact ⟨h.conditional_of_modular (hm _ _ ha hb) (A.meet_le_convolution B hp) hu,
    hu.trans (sup_le_sup inf_le_left inf_le_left),
    (A.anti (le_add_of_nonneg_left ha.le)).trans (A.le_convolution_left B hb),
    (B.anti (le_add_of_nonneg_right hb.le)).trans (A.le_convolution_right B ha)⟩

theorem between_convolution (A B : Flag L)
    (hm : ∀ a b : ℝ, 0 < a → 0 < b → h.ModularPair (A a) (B b))
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hs : u + v = 1) :
    h.Between A B ((A.dilate u hu).convolution (B.dilate v hv)) u v := by
  apply (h.between_iff A B _ hu hv hs).mpr
  exact h.splits_convolution _ _ fun a b ha hb => hm _ _ (div_pos ha hu) (div_pos hb hv)

theorem all_midpoints_iff :
    (∀ A B : Flag L, ∃ C, h.Between A B C (1/2) (1/2)) ↔
      ∀ x y, h.ModularPair x y := by
  refine ⟨h.exact_of_midpoints, ?_⟩
  intro hm A B
  exact ⟨_, h.between_convolution A B (fun _ _ _ _ => hm _ _)
    (by norm_num) (by norm_num) (by norm_num)⟩

theorem all_fractions_iff :
    (∀ A B : Flag L, ∀ u v : ℝ, 0 < u → 0 < v → u + v = 1 →
      ∃! C, h.Between A B C u v) ↔ ∀ x y, h.ModularPair x y := by
  constructor
  · intro hall
    apply h.exact_of_midpoints
    exact fun A B => (hall A B (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)).exists
  · intro hm A B u v hu hv hs
    have hc := h.between_convolution A B (fun _ _ _ _ => hm _ _) hu hv hs
    exact ⟨_, hc, fun _ hd => h.between_unique hu hv hs hd hc⟩

end Filtrations.Rank
