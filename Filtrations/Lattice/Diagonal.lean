import Filtrations.Lattice.Convolution

/-!
# The meet of joins at a fixed sum of thresholds

The entry time of x records the first cut after which the flag lies
below x. The strict inequality at this cut accounts for ties.
-/

noncomputable section
open Set

namespace Filtrations.Flag
variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- The open left endpoint of the positive thresholds with A t ≤ x. -/
def entry (A : Flag L) (x : L) : ℝ := sInf {t : ℝ | 0 < t ∧ A t ≤ x}

private theorem entry_set_nonempty (A : Flag L) (x : L) :
    {t : ℝ | 0 < t ∧ A t ≤ x}.Nonempty := by
  obtain ⟨r,hr⟩ := A.ends
  obtain ⟨t,ht⟩ := exists_gt (max r 0)
  exact ⟨t, (le_max_right _ _).trans_lt ht, (hr _ ((le_max_left ..).trans_lt ht)).trans_le bot_le⟩

theorem entry_nonneg (A : Flag L) (x : L) : 0 ≤ A.entry x :=
  le_csInf (A.entry_set_nonempty x) fun _ h => h.1.le

theorem entry_lt_iff (A : Flag L) (x : L) (t : ℝ) :
    A.entry x < t ↔ 0 < t ∧ A t ≤ x := by
  constructor
  · intro ht
    obtain ⟨u, ⟨_,hux⟩, hut⟩ := exists_lt_of_csInf_lt (A.entry_set_nonempty x) ht
    exact ⟨(A.entry_nonneg x).trans_lt ht, (A.anti hut.le).trans hux⟩
  · rintro ⟨ht, htx⟩
    obtain ⟨r, ⟨hr, hrt⟩, he⟩ := A.left _ ht
    obtain ⟨u,hru,hut⟩ := exists_between hrt
    have hu : A u ≤ x := (he _ ⟨hru, hut.le⟩).trans_le htx
    exact lt_of_le_of_lt (csInf_le (s := {t : ℝ | 0 < t ∧ A t ≤ x})
      ⟨0,fun _ h => h.1.le⟩ ⟨hr.trans hru, hu⟩) hut

theorem level_iff (A : Flag L) {x : L} (hx : x ≠ ⊥) (t : ℝ) :
    0 < t ∧ A t = x ↔ A.entry x < t ∧ t ≤ A.weight x := by
  rw [entry_lt_iff, le_weight_iff _ hx, and_assoc, le_antisymm_iff]

theorem entry_dilate (A : Flag L) {u : ℝ} (hu : 0 < u) (x : L) :
    (A.dilate u hu).entry x = u * A.entry x := by
  apply eq_of_forall_gt_iff
  intro t
  rw [entry_lt_iff, mul_comm u, ← lt_div_iff₀ hu, entry_lt_iff, dilate_apply,
    div_pos_iff_of_pos_right hu]

theorem weight_dilate (A : Flag L) {u : ℝ} (hu : 0 < u) {x : L} (hx : x ≠ ⊥) :
    (A.dilate u hu).weight x = u * A.weight x := by
  apply eq_of_forall_le_iff
  intro t
  rw [le_weight_iff _ hx, mul_comm u, ← div_le_iff₀ hu, le_weight_iff _ hx, dilate_apply]

section Finite
variable [Fintype L]

/-- The set of upper bounds of at least one join on the diagonal. -/
def upperSet (A B : Flag L) (s : ℝ) : Finset L :=
  Finset.univ.filter fun x => A.entry x + B.entry x < s

@[simp] theorem mem_upperSet (A B : Flag L) (s : ℝ) (x : L) :
    x ∈ A.upperSet B s ↔ A.entry x + B.entry x < s := by simp [upperSet]

theorem upperSet_iff (A B : Flag L) (s : ℝ) (x : L) :
    x ∈ A.upperSet B s ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b=s ∧ A a ⊔ B b ≤ x := by
  rw [mem_upperSet]
  constructor
  · intro h
    obtain ⟨a,ha,ha'⟩ := exists_between (show A.entry x < s-B.entry x by linarith)
    have hb : B.entry x < s-a := by linarith
    rw [entry_lt_iff] at ha hb
    exact ⟨a,s-a,ha.1,hb.1,by ring,sup_le ha.2 hb.2⟩
  · rintro ⟨a,b,ha,hb,rfl,hx⟩
    exact add_lt_add ((A.entry_lt_iff x _).mpr ⟨ha,le_sup_left.trans hx⟩)
      ((B.entry_lt_iff x _).mpr ⟨hb,le_sup_right.trans hx⟩)

private theorem upperSet_left (A B : Flag L) {s : ℝ} (hs : 0 < s) :
    ∃ r ∈ Ioo 0 s, ∀ u ∈ Ioc r s, A.upperSet B u = A.upperSet B s := by
  classical
  let T := insert 0 ((A.upperSet B s).image fun x => A.entry x + B.entry x)
  have hn : T.Nonempty := ⟨0, Finset.mem_insert_self ..⟩
  have h0 : 0 ≤ T.max' hn := Finset.le_max' _ _ (Finset.mem_insert_self ..)
  have ht : T.max' hn < s := by
    have hm := T.max'_mem hn
    rcases Finset.mem_insert.mp hm with he | hm
    · exact he.trans_lt hs
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hm
    exact he.symm.trans_lt ((A.mem_upperSet B s x).mp hx)
  obtain ⟨r,hr,hr'⟩ := exists_between ht
  refine ⟨r, ⟨h0.trans_lt hr,hr'⟩, fun u hu => ?_⟩
  ext x
  constructor
  · simp only [mem_upperSet]
    exact fun hx => hx.trans_le hu.2
  · intro hx
    have hx' : A.entry x + B.entry x ∈ T :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)
    exact (A.mem_upperSet B u x).mpr ((Finset.le_max' T _ hx').trans_lt (hr.trans hu.1))

/-- A finite meet at each threshold gives the only possible intermediate flag. -/
def diagonal (A B : Flag L) : Flag L where
  level s := (A.upperSet B s).inf id
  anti a b hab := by
    apply Finset.le_inf
    intro x hx
    apply Finset.inf_le
    simp only [mem_upperSet] at hx ⊢
    exact hx.trans_le hab
  initial t ht := by
    have he : A.upperSet B t = ∅ := by
      ext x
      simp [mem_upperSet]
      exact ht.trans (add_nonneg (A.entry_nonneg x) (B.entry_nonneg x))
    rw [he, Finset.inf_empty]
  ends := by
    refine ⟨A.entry ⊥ + B.entry ⊥, fun s hs => ?_⟩
    exact le_bot_iff.mp (Finset.inf_le (f := id) ((A.mem_upperSet B s ⊥).mpr hs))
  left := by
    intro s hs
    obtain ⟨r,hr,he⟩ := upperSet_left A B hs
    exact ⟨r,hr,fun u hu => by rw [he _ hu]⟩

theorem diagonal_apply (A B : Flag L) (s : ℝ) :
    A.diagonal B s = (A.upperSet B s).inf id := rfl

theorem le_diagonal_iff (A B : Flag L) (s : ℝ) (d : L) :
    d ≤ A.diagonal B s ↔ ∀ a b : ℝ, 0 < a → 0 < b → a+b=s → d ≤ A a ⊔ B b := by
  rw [diagonal_apply, Finset.le_inf_iff]
  constructor
  · intro h a b ha hb hab
    exact h _ ((A.upperSet_iff ..).mpr ⟨a,b,ha,hb,hab,le_rfl⟩)
  · intro h x hx
    obtain ⟨a,b,ha,hb,hab,hx⟩ := (A.upperSet_iff ..).mp hx
    exact (h a b ha hb hab).trans hx

end Finite
end Filtrations.Flag
