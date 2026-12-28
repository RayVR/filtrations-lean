import Filtrations.Geometry.FirstMoment

/-!
# The first moment of the diagonal

The join bound alone implies subadditivity of the first moment.
Conditional independence makes this bound exact. The proof uses
monotonicity on a uniform mesh and does not require a finite lattice.
-/

noncomputable section
open MeasureTheory Set

namespace Filtrations.Rank
open Quadrant

variable {L : Type*} [Lattice L] [BoundedOrder L] (h : Rank L)

/-- Replacing b by a function of b and y cannot increase the information
about x that is additional to y. -/
theorem drop_le {x y z b : L} (hy : y ≤ x) (hz : z ≤ y ⊔ b) :
    h.overlap x z - h.overlap x b ≤ h.overlap y z - h.overlap y b := by
  have hm : y ⊔ z ≤ (x ⊔ z) ⊓ (y ⊔ b) :=
    le_inf (sup_le_sup_right hy _) (sup_le le_sup_left hz)
  have hj : x ⊔ b ≤ x ⊔ z ⊔ (y ⊔ b) :=
    sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right)
  unfold overlap
  linarith [h.mono hm,h.mono hj,h.submod (x ⊔ z) (y ⊔ b)]

theorem drop_ge {x y z b : L} (hy : y ≤ x) (hi : h.conditional x b z = 0) :
    h.overlap y z - h.overlap y b ≤ h.overlap x z - h.overlap x b := by
  have he := h.drop_le hy (show b ≤ y ⊔ (b ⊔ z) from le_sup_left.trans le_sup_right)
  have hn := h.conditional_nonneg y b z
  unfold overlap at he ⊢
  unfold conditional at hi hn
  rw [← sup_assoc, ← sup_assoc y b z] at he
  linarith

variable {A B C : Flag L}

/-- The comparison at the later endpoint uses only the upper bound on C. -/
theorem potential_upper (hc : ∀ a b, 0 < a → 0 < b → C (a+b) ≤ A a ⊔ B b)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a < t) :
    h.potential B C a (A a) - h.potential B C t (A t) ≤ (t-a)*h (A a) := by
  have ht := ha.trans_lt hat
  have h1 : h.potential B C t (A a) ≤ h.potential B C t (A t) :=
    h.potential_compare B C ht.le fun b hb =>
      h.drop_le (A.anti hat.le) (hc _ b ht hb)
  have h2 := (bound_slice ha hat.le (h.integrable_overlap (A a) C)
    (fun _ _ => h.overlap_nonneg _ _) (fun _ _ => h.overlap_le_left _ _)).2
  rw [← h.potential_diff B C ha hat.le (A a)] at h2
  linarith

theorem Splits.left_at {h : Rank L} (hc : h.Splits A B C) {t : ℝ}
    (ht : 0 < t) : A t ≤ C t := by
  obtain ⟨s,hs,he⟩ := C.left t ht
  obtain ⟨u,hu,hut⟩ := exists_between hs.2
  exact (hc.left_le (hs.1.trans hu) hut).trans_eq (he _ ⟨hu,hut.le⟩)

theorem Splits.right_at {h : Rank L} (hc : h.Splits A B C) {t : ℝ}
    (ht : 0 < t) : B t ≤ C t := by
  obtain ⟨s,hs,he⟩ := C.left t ht
  obtain ⟨u,hu,hut⟩ := exists_between hs.2
  exact (hc.right_le (hs.1.trans hu) hut).trans_eq (he _ ⟨hu,hut.le⟩)

/-- The reverse comparison at the earlier endpoint uses independence. -/
theorem potential_lower (hc : h.Splits A B C) {a t : ℝ} (ha : 0 ≤ a) (hat : a < t) :
    (t-a)*h (A t) ≤ h.potential B C a (A a) - h.potential B C t (A t) := by
  have h1 : h.potential B C a (A t) ≤ h.potential B C a (A a) := by
    apply h.potential_compare B C ha
    intro b hb
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add, A.initial _ le_rfl]
      have ht := h.drop_le (le_top : A t ≤ ⊤)
        (show B b ≤ A t ⊔ C b from (hc.right_at hb).trans le_sup_right)
      linarith
    exact h.drop_ge (A.anti hat.le) (hc a b ha hb).1
  have h2 := (bound_slice ha hat.le (h.integrable_overlap (A t) C)
    (x := h (A t)) (fun s hs => (h.overlap_of_le
      ((hc.left_at (ha.trans_lt hat)).trans (C.anti hs.2))).ge)
    (fun _ _ => h.overlap_le_left _ _)).1
  rw [← h.potential_diff B C ha hat.le (A t)] at h2
  linarith

/-- Telescoping on a uniform mesh loses at most its width times the
total rank drop. Arbitrarily small widths force the endpoint inequality. -/
private theorem mesh (f g : ℝ → ℝ) (hend : ∃ r, ∀ t > r, f t = 0 ∧ g t = 0)
    (hstep : ∀ a t, 0 ≤ a → a < t → f a - f t ≤ (t-a)*(g a-g t)) : f 0 ≤ 0 := by
  by_contra! hf
  obtain ⟨r,hr⟩ := hend
  let δ := f 0 / (|g 0| + 1)
  have hp : 0 < |g 0| + 1 := by positivity
  have hd : 0 < δ := div_pos hf hp
  have he : δ*(|g 0|+1) = f 0 := div_mul_cancel₀ _ hp.ne'
  have hs (n : ℕ) : f 0 - f (n*δ) ≤ δ*(g 0 - g (n*δ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      have ht := hstep (n*δ) (n*δ+δ) (by positivity) (by linarith)
      rw [add_sub_cancel_left] at ht
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (r/δ)
  obtain ⟨hnf,hng⟩ := hr _ ((div_lt_iff₀ hd).mp hn)
  specialize hs n
  rw [hnf,hng] at hs
  linarith [mul_le_mul_of_nonneg_left (le_abs_self (g 0)) hd.le]

private def errorTerm (A B C : Flag L) (a : ℝ) : ℝ :=
  h.potential B C a (A a) - ∫ s in Ioi a, h (A s)

private theorem errors_end (A B C : Flag L) :
    ∃ r, ∀ t > r, h.errorTerm A B C t = 0 ∧ h (A t) = 0 := by
  obtain ⟨r,hr⟩ := A.ends
  refine ⟨r,fun t ht => ?_⟩
  have hz : (∫ s in Ioi t, h (A s)) = 0 := by
    have hzero : (fun s => h (A s)) =ᵐ[volume.restrict (Ioi t)] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (congrArg h.val (hr _ (ht.trans hs))).trans h.bot
    rw [integral_congr_ae hzero]
    simp
  simp [errorTerm,hr _ ht,h.potential_bot,hz]

private theorem rank_slice (A : Flag L) {a t : ℝ} (ha : 0 ≤ a) (hat : a < t) :
    (t-a)*h (A t) ≤ (∫ s in Ioc a t, h (A s)) ∧
      (∫ s in Ioc a t, h (A s)) ≤ (t-a)*h (A a) :=
  bound_slice ha hat.le (h.integrable_rank A) (fun _ hs => h.mono (A.anti hs.2))
    (fun _ hs => h.mono (A.anti hs.1.le))

theorem moment_le (hc : ∀ a b, 0 < a → 0 < b → C (a+b) ≤ A a ⊔ B b) :
    h.moment C ≤ h.moment A + h.moment B := by
  have he : h.errorTerm A B C 0 ≤ 0 := by
    apply mesh _ (fun t => h (A t)) (h.errors_end A B C)
    intro a t ha hat
    have hl := (h.rank_slice A ha hat).1
    rw [← h.moment_diff A ha hat.le] at hl
    unfold errorTerm
    linarith [h.potential_upper hc ha hat]
  rw [errorTerm,A.initial 0 le_rfl,h.potential_zero] at he
  change h.moment C - h.moment B - h.moment A ≤ 0 at he
  linarith

theorem moment_eq (hc : h.Splits A B C) : h.moment C = h.moment A + h.moment B := by
  apply le_antisymm (h.moment_le (fun a b ha hb => (hc a b ha hb).2.1))
  have he : -h.errorTerm A B C 0 ≤ 0 := by
    refine mesh (fun t => -h.errorTerm A B C t) (fun t => h (A t)) ?_ ?_
    · obtain ⟨r,hr⟩ := h.errors_end A B C
      exact ⟨r,fun t ht => ⟨neg_eq_zero.mpr (hr t ht).1,(hr t ht).2⟩⟩
    intro a t ha hat
    have hl := (h.rank_slice A ha hat).2
    rw [← h.moment_diff A ha hat.le] at hl
    dsimp only [errorTerm]
    linarith [h.potential_lower hc ha hat]
  rw [errorTerm,A.initial 0 le_rfl,h.potential_zero] at he
  change -(h.moment C - h.moment B - h.moment A) ≤ 0 at he
  linarith

end Filtrations.Rank
