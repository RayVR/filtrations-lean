import Filtrations.Lattice.Flag

/-!
# The convolution of two flags

For a finite lattice the supremum of the intersections at thresholds
with sum at least t defines a flag. No modular law is required here.
-/

noncomputable section
open Set

namespace Filtrations.Flag

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- The last threshold at which a nonzero element is present. -/
def weight (A : Flag L) (x : L) : ℝ := sSup {t : ℝ | x ≤ A t}

theorem le_weight_iff (A : Flag L) {x : L} (hx : x ≠ ⊥) (t : ℝ) :
    t ≤ A.weight x ↔ x ≤ A t := by
  have h0 : x ≤ A 0 := by rw [A.initial 0 le_rfl]; exact le_top
  have hb : BddAbove {s : ℝ | x ≤ A s} := by
    obtain ⟨r, hr⟩ := A.ends
    refine ⟨r, fun s hxs => le_of_not_gt fun hs => hx ?_⟩
    exact le_bot_iff.mp ((show x ≤ A s from hxs).trans_eq (hr s hs))
  constructor
  · intro ht
    rcases le_or_gt t 0 with ht0 | ht0
    · exact h0.trans (A.anti ht0)
    obtain ⟨s, hs, he⟩ := A.left t ht0
    have hn : {s : ℝ | x ≤ A s}.Nonempty := ⟨0, h0⟩
    obtain ⟨u, hu, hsu⟩ := exists_lt_of_lt_csSup hn (hs.2.trans_le ht)
    rcases le_total u t with hut | hut
    · exact (show x ≤ A u from hu).trans_eq (he _ ⟨hsu, hut⟩)
    · exact (show x ≤ A u from hu).trans (A.anti hut)
  · exact fun ht => le_csSup hb ht

/-- A finite supremum of elements with prescribed cutoffs. -/
def cutoff (w : L → ℝ) (s : Finset L) (t : ℝ) : L :=
  s.sup fun x => if t ≤ w x then x else ⊥

theorem cutoff_left (w : L → ℝ) (s : Finset L) {t : ℝ} (ht : 0 < t) :
    ∃ r ∈ Ioo 0 t, ∀ u ∈ Ioc r t, cutoff w s u = cutoff w s t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨t/2, ⟨half_pos ht, half_lt_self ht⟩, fun _ _ => by simp [cutoff]⟩
  | @insert x s hx ih =>
    obtain ⟨r, ⟨hr, hrt⟩, he⟩ := ih
    by_cases h : t ≤ w x
    · refine ⟨r, ⟨hr, hrt⟩, fun u hu => ?_⟩
      have hf := he u hu
      unfold cutoff at hf ⊢
      rw [Finset.sup_insert, Finset.sup_insert, if_pos (hu.2.trans h), if_pos h, hf]
    · refine ⟨max r (w x), ⟨hr.trans_le (le_max_left _ _), max_lt hrt (lt_of_not_ge h)⟩,
        fun u hu => ?_⟩
      have hf := he u ⟨(le_max_left ..).trans_lt hu.1, hu.2⟩
      have hlo := (le_max_right r (w x)).trans_lt hu.1
      unfold cutoff at hf ⊢
      rw [Finset.sup_insert, Finset.sup_insert, if_neg (not_le.mpr hlo), if_neg h, hf]

variable [Fintype L]

/-- Add the two last thresholds and take the supremum at each level. -/
def convolution (A B : Flag L) : Flag L where
  level t := if t ≤ 0 then ⊤ else cutoff (fun x => A.weight x + B.weight x) Finset.univ t
  anti := by
    intro a b hab
    dsimp only
    by_cases ha : a ≤ 0
    · rw [if_pos ha]
      exact le_top
    rw [if_neg ha, if_neg (fun hb => ha (hab.trans hb))]
    apply Finset.sup_le
    intro x hx
    refine Finset.le_sup_of_le hx ?_
    dsimp only
    split
    · next h => rw [if_pos (hab.trans h)]
    · exact bot_le
  initial t ht := if_pos ht
  ends := by
    obtain ⟨x, _, hx⟩ := Finset.exists_max_image (Finset.univ : Finset L)
      (fun x => A.weight x + B.weight x) Finset.univ_nonempty
    refine ⟨max 0 (A.weight x + B.weight x), ?_⟩
    intro t ht
    have ht0 := (le_max_left ..).trans_lt ht
    rw [if_neg (not_le.mpr ht0), cutoff, Finset.sup_eq_bot_iff]
    exact fun y hy => if_neg (not_le.mpr ((hx y hy).trans_lt ((le_max_right ..).trans_lt ht)))
  left := by
    intro t ht
    obtain ⟨r, hr, he⟩ := cutoff_left (fun x => A.weight x + B.weight x) Finset.univ ht
    refine ⟨r, hr, fun u hu => ?_⟩
    rw [if_neg (not_le.mpr (hr.1.trans hu.1)), if_neg (not_le.mpr ht), he _ hu]

theorem convolution_pos (A B : Flag L) {t : ℝ} (ht : 0 < t) :
    A.convolution B t = cutoff (fun x => A.weight x + B.weight x) Finset.univ t := by
  simp only [convolution, if_neg (not_le.mpr ht)]

theorem meet_le_convolution (A B : Flag L) {a b : ℝ} (hp : 0 < a+b) :
    A a ⊓ B b ≤ A.convolution B (a+b) := by
  by_cases hx : A a ⊓ B b = ⊥
  · rw [hx]; exact bot_le
  rw [convolution_pos A B hp, cutoff]
  refine Finset.le_sup_of_le (Finset.mem_univ (A a ⊓ B b)) ?_
  have h1 := (A.le_weight_iff hx a).mpr inf_le_left
  have h2 := (B.le_weight_iff hx b).mpr inf_le_right
  rw [if_pos (add_le_add h1 h2)]

theorem le_convolution_left (A B : Flag L) {t : ℝ} (ht : 0 < t) :
    A t ≤ A.convolution B t := by
  have hh := A.meet_le_convolution B (a := t) (b := 0) (by simpa using ht)
  simpa only [add_zero, B.initial 0 le_rfl, inf_top_eq] using hh

theorem le_convolution_right (A B : Flag L) {t : ℝ} (ht : 0 < t) :
    B t ≤ A.convolution B t := by
  have hh := A.meet_le_convolution B (a := 0) (b := t) (by simpa using ht)
  simpa only [zero_add, A.initial 0 le_rfl, top_inf_eq] using hh

theorem convolution_split (A B : Flag L) {a b : ℝ} (hp : 0 < a+b) :
    A.convolution B (a+b) ≤ (A a ⊓ A.convolution B (a+b)) ⊔ (B b ⊓ A.convolution B (a+b)) := by
  let z := A.convolution B (a+b)
  change A.convolution B (a+b) ≤ (A a ⊓ z) ⊔ (B b ⊓ z)
  conv_lhs => rw [A.convolution_pos B hp, cutoff]
  apply Finset.sup_le
  intro x hx
  dsimp only
  split
  · next hw =>
    by_cases hx0 : x = ⊥
    · rw [hx0]; exact bot_le
    have hxz : x ≤ z := by
      unfold z
      rw [A.convolution_pos B hp, cutoff]
      refine Finset.le_sup_of_le hx ?_
      rw [if_pos hw]
    by_cases ha : a ≤ A.weight x
    · exact (le_inf ((A.le_weight_iff hx0 a).mp ha) hxz).trans le_sup_left
    · have hb : b ≤ B.weight x := by linarith
      exact (le_inf ((B.le_weight_iff hx0 b).mp hb) hxz).trans le_sup_right
  · exact bot_le

end Filtrations.Flag
