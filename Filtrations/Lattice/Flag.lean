import Filtrations.Lattice.Rank
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Nonnegative real filtrations

At a jump the flag takes its value from the left. Nonpositive thresholds
have the top value. This convention gives actual equality of flags.
-/

noncomputable section
open Set

namespace Filtrations

/-- A decreasing family of levels with bounded positive support. -/
@[ext] structure Flag (L : Type*) [Lattice L] [BoundedOrder L] where
  level : ℝ → L
  anti : Antitone level
  initial : ∀ t ≤ 0, level t = ⊤
  ends : ∃ r : ℝ, ∀ t > r, level t = ⊥
  left : ∀ t : ℝ, 0 < t → ∃ s ∈ Ioo 0 t, ∀ u ∈ Ioc s t, level u = level t

namespace Flag

variable {L : Type*} [Lattice L] [BoundedOrder L]

instance : CoeFun (Flag L) (fun _ => ℝ → L) := ⟨level⟩

theorem eq_of_pos {A B : Flag L} (h : ∀ t : ℝ, 0 < t → A t = B t) : A = B := by
  apply Flag.ext
  funext t
  rcases le_or_gt t 0 with ht | ht
  · rw [A.initial _ ht, B.initial _ ht]
  · exact h t ht

/-- Multiply all weights by a positive number. -/
def dilate (A : Flag L) (c : ℝ) (hc : 0 < c) : Flag L where
  level t := A (t / c)
  anti _ _ hab := A.anti (div_le_div_of_nonneg_right hab hc.le)
  initial _ ht := A.initial _ (div_nonpos_of_nonpos_of_nonneg ht hc.le)
  ends := by
    obtain ⟨r, hr⟩ := A.ends
    exact ⟨r * c, fun t ht => hr _ ((lt_div_iff₀ hc).mpr ht)⟩
  left := by
    intro t ht
    obtain ⟨s, ⟨hs, hst⟩, he⟩ := A.left _ (div_pos ht hc)
    refine ⟨s * c, ⟨mul_pos hs hc, (lt_div_iff₀ hc).mp hst⟩, ?_⟩
    exact fun u hu => he _ ⟨(lt_div_iff₀ hc).mpr hu.1, div_le_div_of_nonneg_right hu.2 hc.le⟩

@[simp] theorem dilate_apply (A : Flag L) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    A.dilate c hc t = A (t / c) := rfl

/-- A single observation, present until the threshold reaches one. -/
def single (x : L) : Flag L where
  level t := if t ≤ 0 then ⊤ else if t ≤ 1 then x else ⊥
  anti := by
    intro a b hab
    dsimp only
    split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | (exfalso; linarith)
  initial t ht := by simp [ht]
  ends := ⟨1, fun t ht => by simp [not_le.mpr ht, not_le.mpr (show 0 < t by linarith)]⟩
  left := by
    intro t ht
    by_cases h : t ≤ 1
    · refine ⟨t / 2, ⟨by linarith, by linarith⟩, fun u hu => ?_⟩
      have hu0 : 0 < u := by linarith [hu.1]
      simp [not_le.mpr hu0, not_le.mpr ht, h, hu.2.trans h]
    · refine ⟨1, ⟨zero_lt_one, lt_of_not_ge h⟩, fun u hu => ?_⟩
      have hu0 : 0 < u := zero_lt_one.trans hu.1
      simp [not_le.mpr hu0, not_le.mpr ht, not_le.mpr hu.1, h]

theorem single_pos (x : L) {t : ℝ} (ht : 0 < t) :
    single x t = if t ≤ 1 then x else ⊥ := by
  simp [single, not_le.mpr ht]

/-- Join two flags at each threshold. -/
def join (A B : Flag L) : Flag L where
  level t := A t ⊔ B t
  anti _ _ hab := sup_le_sup (A.anti hab) (B.anti hab)
  initial t ht := by rw [A.initial _ ht, top_sup_eq]
  ends := by
    obtain ⟨a, ha⟩ := A.ends
    obtain ⟨b, hb⟩ := B.ends
    exact ⟨max a b, fun t ht => by
      rw [ha _ ((le_max_left a b).trans_lt ht), hb _ ((le_max_right a b).trans_lt ht), sup_idem]⟩
  left := by
    intro t ht
    obtain ⟨a, ⟨ha, hat⟩, hA⟩ := A.left _ ht
    obtain ⟨b, ⟨_, hbt⟩, hB⟩ := B.left _ ht
    refine ⟨max a b, ⟨ha.trans_le (le_max_left a b), max_lt hat hbt⟩, fun u hu => ?_⟩
    rw [hA u ⟨(le_max_left a b).trans_lt hu.1, hu.2⟩,
      hB u ⟨(le_max_right a b).trans_lt hu.1, hu.2⟩]

@[simp] theorem join_apply (A B : Flag L) (t : ℝ) : A.join B t = A t ⊔ B t := rfl

theorem measurable_fiber (A : Flag L) (x : L) : MeasurableSet {t | A t = x} := by
  apply Set.OrdConnected.measurableSet
  constructor
  intro a ha b hb u hu
  change A a = x at ha
  change A b = x at hb
  exact le_antisymm ((A.anti hu.1).trans_eq ha) (hb.symm.trans_le (A.anti hu.2))

/-- Every value occurs at a rational threshold. The lattice itself can be uncountable. -/
theorem countable_range (A : Flag L) : (Set.range A.level).Countable := by
  refine (Set.countable_range fun q : ℚ => A q).mono ?_
  rintro _ ⟨t, rfl⟩
  rcases le_or_gt t 0 with ht | ht
  · exact ⟨0, by simp only [Rat.cast_zero, A.initial _ le_rfl, A.initial _ ht]⟩
  obtain ⟨s, hs, he⟩ := A.left t ht
  obtain ⟨q, hq, hqt⟩ := exists_rat_btwn hs.2
  exact ⟨q, he _ ⟨hq, hqt.le⟩⟩

theorem measurable_pair (A B : Flag L) (f : L → L → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {u v : Ω → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun p => f (A (u p)) (B (v p))) := by
  intro s _
  let S := {xy : L × L | xy ∈ Set.range A.level ×ˢ Set.range B.level ∧ f xy.1 xy.2 ∈ s}
  have hc : S.Countable := (A.countable_range.prod B.countable_range).mono fun _ h => h.1
  have he : (fun p => f (A (u p)) (B (v p))) ⁻¹' s =
      ⋃ xy ∈ S, (u ⁻¹' {t | A t = xy.1}) ∩ (v ⁻¹' {t | B t = xy.2}) := by
    ext p
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_setOf_eq]
    constructor
    · exact fun hp => ⟨(A (u p), B (v p)), ⟨⟨⟨u p, rfl⟩, ⟨v p, rfl⟩⟩, hp⟩, rfl, rfl⟩
    · rintro ⟨⟨x,y⟩, hxy, rfl, rfl⟩
      exact hxy.2
  rw [he]
  exact MeasurableSet.biUnion hc fun xy _ =>
    (hu (A.measurable_fiber xy.1)).inter (hv (B.measurable_fiber xy.2))

end Flag
end Filtrations
