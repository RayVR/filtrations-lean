import Filtrations.Geometry.Metric

/-!
# Equality in the triangle inequality

The point at a specified fraction of a segment, if it exists, is unique.
At each threshold it must be the greatest lower bound of all the joins
on the corresponding diagonal. The proof needs no completeness of the lattice.
-/

noncomputable section
open Set

namespace Filtrations.Rank

variable {L : Type*} [Lattice L] [BoundedOrder L] (h : Rank L)

/-- A point at distances v and u times the length of the segment, respectively. -/
def Between (A B C : Flag L) (u v : ℝ) : Prop :=
  h.distance A C = v * h.distance A B ∧ h.distance B C = u * h.distance A B

/-- The equality conditions on the diagonal a + b. The endpoint flags
already include their respective scale factors. -/
def Splits (A B C : Flag L) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    h.conditional (A a) (B b) (C (a + b)) = 0 ∧
    C (a + b) ≤ A a ⊔ B b ∧ A (a + b) ≤ C b ∧ B (a + b) ≤ C a

private theorem scalar_equality {x y z u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hs : u + v = 1) (hz : 0 ≤ z) (ht : z ≤ x + y) :
    x = v * z ∧ y = u * z ↔ u*x^2 + v*y^2 = u*v*z^2 := by
  constructor
  · rintro ⟨rfl, rfl⟩
    rw [show v = 1-u by linarith]
    ring
  · intro he
    have hid : (u*x-v*y)^2 + u*v*((x+y)^2-z^2) = 0 := by
      calc
        _ = (u+v)*(u*x^2+v*y^2) - u*v*z^2 := by ring
        _ = 0 := by rw [hs, he]; ring
    have hn : 0 ≤ (x+y)^2-z^2 :=
      sub_nonneg.mpr ((sq_le_sq₀ hz (hz.trans ht)).mpr ht)
    obtain ⟨h1,h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
      (mul_nonneg (mul_pos hu hv).le hn)).mp hid
    have hxy := sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
    have hz' := (sq_eq_sq₀ (hz.trans ht) hz).mp
      (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (mul_pos hu hv).ne'))
    constructor
    · nlinarith [congrArg (fun t => t*x) hs, congrArg (fun t => v*t) hz']
    · nlinarith [congrArg (fun t => t*y) hs, congrArg (fun t => u*t) hz']

theorem between_iff (A B C : Flag L) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hs : u + v = 1) :
    h.Between A B C u v ↔ h.Splits (A.dilate u hu) (B.dilate v hv) C := by
  have ht : h.distance A B ≤ h.distance A C + h.distance B C := by
    rw [h.distance_comm B C]
    exact h.distance_triangle A C B
  rw [Between, scalar_equality hu hv hs (h.distance_nonneg A B) ht,
    h.distance_sq, h.distance_sq, h.distance_sq, h.weighted_equality_iff A B C hu hv hs]
  simp only [Splits, h.defect_zero_iff]

/-- Under conditional independence, the common part of a smaller joint
observation and the first side can use only the smaller first side. -/
theorem remove_independent {x x' y t d : L} (hsub : x' ≤ x)
    (hi : h.conditional x y t = 0) (hd : d ≤ x ⊔ t) (hd' : d ≤ x' ⊔ y) :
    d ≤ x' ⊔ t := by
  have h1 : x' ⊔ t ≤ (x ⊔ t) ⊓ (x' ⊔ y ⊔ t) :=
    le_inf (sup_le_sup_right hsub _) (sup_le_sup_right le_sup_left _)
  have h2 : x ⊔ t ⊔ (x' ⊔ y ⊔ t) = x ⊔ y ⊔ t := by
    apply le_antisymm
    · exact sup_le (sup_le_sup_right le_sup_left _) (sup_le_sup_right (sup_le_sup_right hsub _) _)
    · exact sup_le (sup_le (le_sup_left.trans le_sup_left)
        (le_sup_right.trans (le_sup_left.trans le_sup_right))) (le_sup_right.trans le_sup_left)
  have h3 := h.submod (x ⊔ t) (x' ⊔ y ⊔ t)
  rw [h2] at h3
  have h4 := h.conditional_nonneg x' y t
  unfold conditional at hi h4
  have he := h.eq_of_le h1 (by linarith)
  exact (le_inf hd (hd'.trans le_sup_left)).trans he.ge

namespace Splits

variable {h} {A B C : Flag L} (hs : h.Splits A B C)
include hs

theorem upper {s a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b = s) :
    C s ≤ A a ⊔ B b := by
  rw [← hab]
  exact (hs a b ha hb).2.1

theorem left_le {t s : ℝ} (hs' : 0 < s) (ht : s < t) : A t ≤ C s := by
  have hh := (hs (t-s) s (sub_pos.mpr ht) hs').2.2.1
  rwa [sub_add_cancel] at hh

theorem right_le {t s : ℝ} (hs' : 0 < s) (ht : s < t) : B t ≤ C s := by
  have hh := (hs s (t-s) hs' (sub_pos.mpr ht)).2.2.2
  rwa [add_sub_cancel] at hh

/-- Each level of an interpolant is the greatest common lower bound of
the joins on the diagonal. A slightly lower diagonal supplies independence. -/
theorem greatest {s : ℝ} (hs0 : 0 < s) {d : L}
    (hd : ∀ a b : ℝ, 0 < a → 0 < b → a+b = s → d ≤ A a ⊔ B b) :
    d ≤ C s := by
  obtain ⟨r, ⟨hr, hrs⟩, hc⟩ := C.left _ hs0
  let δ := (s-r)/3
  have hδ : 0 < δ := by unfold δ; linarith
  have hu : 0 < s - 2*δ := by unfold δ; linarith
  have hC : C (s-δ) = C s := hc _ ⟨by unfold δ; linarith, by linarith⟩
  have hD : C (s-2*δ) = C s := hc _ ⟨by unfold δ; linarith, by linarith⟩
  have step (n : ℕ) : ∀ a : ℝ, 0 < a → a < s → a ≤ n * δ → d ≤ A a ⊔ C s := by
    induction n with
    | zero =>
      intro a ha _ hle
      simp only [Nat.cast_zero, zero_mul] at hle
      exact (not_le.mpr ha hle).elim
    | succ n ih =>
      intro a ha has hn
      have hd' := hd a (s-a) ha (sub_pos.mpr has) (by ring)
      by_cases hsmall : a ≤ δ
      · have hb : B (s-a) ≤ C s := hD ▸ hs.right_le hu (by linarith)
        exact hd'.trans (sup_le_sup_left hb _)
      push_neg at hsmall
      rw [Nat.cast_succ, add_mul, one_mul] at hn
      have hp := ih (a-δ) (by linarith) (by linarith) (by linarith)
      have hi := (hs (a-δ) (s-a) (sub_pos.mpr hsmall) (sub_pos.mpr has)).1
      rw [show a-δ+(s-a) = s-δ by ring, hC] at hi
      exact h.remove_independent (A.anti (by linarith : a-δ ≤ a)) hi hp hd'
  obtain ⟨n, hn⟩ := exists_nat_gt (s/δ)
  have hn' := (div_lt_iff₀ hδ).mp hn
  have hlast := step n (s-δ) (by linarith) (by linarith) (by linarith)
  have ha : A (s-δ) ≤ C s := hD ▸ hs.left_le hu (by linarith)
  exact hlast.trans (sup_le ha le_rfl)

theorem unique {D : Flag L} (ht : h.Splits A B D) : C = D := by
  apply Flag.eq_of_pos
  intro s hs0
  exact le_antisymm (ht.greatest hs0 fun _ _ ha hb he => hs.upper ha hb he)
    (hs.greatest hs0 fun _ _ ha hb he => ht.upper ha hb he)

end Splits

theorem between_unique {A B C D : Flag L} {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hs : u + v = 1) (hc : h.Between A B C u v) (hd : h.Between A B D u v) : C = D :=
  ((h.between_iff A B C hu hv hs).mp hc).unique ((h.between_iff A B D hu hv hs).mp hd)

end Filtrations.Rank
