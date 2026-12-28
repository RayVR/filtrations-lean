import Filtrations.Information.Disjoint
import Filtrations.Geometry.Spectrum

/-!
# Interpolation with a visible summand

Disclose a common label to a fixed height on both flags. All lower levels
may depend on the label. The set of admissible fractions is exactly the
intersection of the two sets for the separate samples.
-/

noncomputable section
namespace Filtrations.Observation
variable {Ω Ψ : Type*} {d u v : ℝ}

def tagged (A : Flag (Observation Ω)) (D : Flag (Observation Ψ)) (hd : 0 < d) :
    Flag (Observation (Ω ⊕ Ψ)) where
  level s := if s ≤ d then block (A s) (D s) else ⊥
  initial s hs := by rw [if_pos (hs.trans hd.le),A.initial _ hs,D.initial _ hs,block_top]
  anti a b hab := by
    dsimp only
    by_cases hb : b ≤ d
    · rw [if_pos hb,if_pos (hab.trans hb)]
      exact block_mono (A.anti hab) (D.anti hab)
    rw [if_neg hb]
    exact bot_le
  ends := ⟨d,fun _ hs => if_neg (not_le.mpr hs)⟩
  left := by
    intro t ht
    by_cases ht' : t ≤ d
    · obtain ⟨r,hr,ha⟩ := A.left t ht
      obtain ⟨s,hs,hb⟩ := D.left t ht
      refine ⟨max r s,⟨hr.1.trans_le (le_max_left ..),max_lt hr.2 hs.2⟩,fun p hp => ?_⟩
      rw [if_pos (hp.2.trans ht'),if_pos ht',
        ha _ ⟨(le_max_left ..).trans_lt hp.1,hp.2⟩,
        hb _ ⟨(le_max_right ..).trans_lt hp.1,hp.2⟩]
    exact ⟨d,⟨hd,lt_of_not_ge ht'⟩,fun _ hp => by rw [if_neg (not_le.mpr hp.1),if_neg ht']⟩

theorem tagged_ends (A : Flag (Observation Ω)) (D : Flag (Observation Ψ)) (hd : 0 < d) :
    ∀ s > d, tagged A D hd s = ⊥ := fun _ hs => if_neg (not_le.mpr hs)

theorem tagged_apply (A : Flag (Observation Ω)) (D : Flag (Observation Ψ)) (hd : 0 < d)
    {a : ℝ} (ha : a ≤ d) : tagged A D hd a = block (A a) (D a) := if_pos ha

theorem dilate_tagged (A : Flag (Observation Ω)) (D : Flag (Observation Ψ))
    (hd : 0 < d) (hu : 0 < u) : (tagged A D hd).dilate u hu =
      tagged (A.dilate u hu) (D.dilate u hu) (mul_pos hd hu) := by
  apply Flag.eq_of_pos
  intro s _
  simp only [Flag.dilate_apply, tagged,div_le_iff₀ hu]

variable {A B : Flag (Observation Ω)} {D E : Flag (Observation Ψ)}

private theorem tagged_join (hu : 0 < u) (hv : 0 < v)
    (hA : ∀ t > u, A t = ⊥) (hB : ∀ t > v, B t = ⊥)
    (hD : ∀ t > u, D t = ⊥) (hE : ∀ t > v, E t = ⊥)
    {a b : ℝ} (hs : a+b ≤ u+v) :
    tagged A D hu a ⊔ tagged B E hv b = block (A a ⊔ B b) (D a ⊔ E b) := by
  rcases le_or_gt a u with ha | ha
  · rw [tagged_apply _ _ _ ha]
    rcases le_or_gt b v with hb | hb
    · rw [tagged_apply _ _ _ hb,block_join]
    rw [tagged_ends _ _ _ _ hb,hB _ hb,hE _ hb,sup_bot_eq,sup_bot_eq,sup_bot_eq]
  have hb : b ≤ v := by linarith
  rw [tagged_ends _ _ _ _ ha,tagged_apply _ _ _ hb,hA _ ha,hD _ ha,
    bot_sup_eq,bot_sup_eq,bot_sup_eq]

section Diagonal

variable [Fintype (Observation Ω)] [Fintype (Observation Ψ)]
  [Fintype (Observation (Ω ⊕ Ψ))]

theorem diagonal_tagged (hu : 0 < u) (hv : 0 < v)
    (hA : ∀ t > u, A t = ⊥) (hB : ∀ t > v, B t = ⊥)
    (hD : ∀ t > u, D t = ⊥) (hE : ∀ t > v, E t = ⊥)
    {s : ℝ} (hs : s ≤ u+v) :
    (tagged A D hu).diagonal (tagged B E hv) s =
      block (A.diagonal B s) (D.diagonal E s) := by
  let C := (tagged A D hu).diagonal (tagged B E hv) s
  have hm (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (he : a+b=s) :
      C ≤ block (A a ⊔ B b) (D a ⊔ E b) := by
    rw [← tagged_join hu hv hA hB hD hE (he.trans_le hs)]
    exact ((tagged A D hu).le_diagonal_iff (tagged B E hv) s C).mp le_rfl a b ha hb he
  apply le_antisymm
  · apply le_block_iff.mpr
    exact ⟨(A.le_diagonal_iff B s _).mpr fun a b ha hb he =>
      (le_block_iff.mp (hm a b ha hb he)).1,
      (D.le_diagonal_iff E s _).mpr fun a b ha hb he =>
      (le_block_iff.mp (hm a b ha hb he)).2⟩
  apply (Flag.le_diagonal_iff ..).mpr
  intro a b ha hb he
  rw [tagged_join hu hv hA hB hD hE (he.trans_le hs)]
  exact block_mono ((A.le_diagonal_iff B s _).mp le_rfl a b ha hb he)
    ((D.le_diagonal_iff E s _).mp le_rfl a b ha hb he)

end Diagonal

variable [Fintype Ω] [Fintype Ψ] [Nonempty Ω] [Nonempty Ψ]

private theorem zero_condition {L : Type*} [Lattice L] [OrderBot L] (h : Rank L) (x y : L) :
    h.conditional ⊥ x y = 0 ∧ h.conditional x ⊥ y = 0 := by
  simp only [Rank.conditional, bot_sup_eq,sup_bot_eq]
  constructor <;> ring

private theorem test_tagged [Fintype (Observation Ω)] [Fintype (Observation Ψ)]
    [Fintype (Observation (Ω ⊕ Ψ))] (hu : 0 < u) (hv : 0 < v)
    (hA : ∀ t > u, A t = ⊥) (hB : ∀ t > v, B t = ⊥)
    (hD : ∀ t > u, D t = ⊥) (hE : ∀ t > v, E t = ⊥) (a b : ℝ) :
    (uniformRank (Ω ⊕ Ψ)).conditional (tagged A D hu a) (tagged B E hv b)
      ((tagged A D hu).diagonal (tagged B E hv) (a+b)) = 0 ↔
    (uniformRank Ω).conditional (A a) (B b) (A.diagonal B (a+b)) = 0 ∧
    (uniformRank Ψ).conditional (D a) (E b) (D.diagonal E (a+b)) = 0 := by
  rcases le_or_gt a u with ha | ha
  · rcases le_or_gt b v with hb | hb
    · rw [tagged_apply _ _ _ ha,tagged_apply _ _ _ hb,
        diagonal_tagged hu hv hA hB hD hE (add_le_add ha hb), conditional_block,
        add_eq_zero_iff_of_nonneg
          (mul_nonneg share_pos.le ((uniformRank Ω).conditional_nonneg _ _ _))
          (mul_nonneg share_pos.le ((uniformRank Ψ).conditional_nonneg _ _ _)),
        mul_eq_zero, mul_eq_zero,or_iff_right share_pos.ne', or_iff_right share_pos.ne']
    rw [tagged_ends _ _ _ _ hb,hB _ hb,hE _ hb]
    simp only [(zero_condition _ _ _).2, and_self]
  rw [tagged_ends _ _ _ _ ha,hA _ ha,hD _ ha]
  simp only [(zero_condition _ _ _).1, and_self]

omit [Fintype Ω] [Nonempty Ω] in
private theorem dilate_ends (hu : 0 < u) (hA : ∀ t > d, A t = ⊥) :
    ∀ t > d*u, A.dilate u hu t = ⊥ :=
  fun _ ht => hA _ ((lt_div_iff₀ hu).mpr ht)

theorem admits_tagged (hd : 0 < d)
    (hA : ∀ t > d, A t = ⊥) (hB : ∀ t > d, B t = ⊥)
    (hD : ∀ t > d, D t = ⊥) (hE : ∀ t > d, E t = ⊥)
    (hu : 0 < u) (hu' : u < 1) :
    (uniformRank (Ω ⊕ Ψ)).Admits (tagged A D hd) (tagged B E hd) u ↔
    (uniformRank Ω).Admits A B u ∧ (uniformRank Ψ).Admits D E u := by
  letI : Fintype (Observation Ω) := @Fintype.ofFinite _ finite
  letI : Fintype (Observation Ψ) := @Fintype.ofFinite _ finite
  letI : Fintype (Observation (Ω ⊕ Ψ)) := @Fintype.ofFinite _ finite
  have hv := sub_pos.mpr hu'
  simp only [Rank.Admits, Rank.between_iff _ _ _ _ hu hv (show u + (1-u) = 1 by ring),
    Rank.exists_splits_iff, dilate_tagged, test_tagged (mul_pos hd hu) (mul_pos hd hv)
      (dilate_ends hu hA) (dilate_ends hv hB) (dilate_ends hu hD) (dilate_ends hv hE)]
  exact ⟨fun H => ⟨fun a b ha hb => (H a b ha hb).1,fun a b ha hb => (H a b ha hb).2⟩,
    fun H a b ha hb => ⟨H.1 a b ha hb,H.2 a b ha hb⟩⟩

end Filtrations.Observation
