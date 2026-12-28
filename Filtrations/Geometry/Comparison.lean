import Filtrations.Geometry.Volume

/-!
# Comparison at every intermediate point

The conditional rank is generally not strictly increasing. Adding it to
the original rank gives an admissible test. Its first moment gives the
pairing inequality along every segment that exists.
-/

noncomputable section
open MeasureTheory Set

namespace Filtrations.Rank
open Quadrant

variable {L : Type*} [Lattice L] [BoundedOrder L] (h : Rank L)

/-- The original rank plus its conditional rank given z. -/
def testRank (z : L) : Rank L where
  val x := h x + (h (x ⊔ z) - h z)
  zero := by rw [h.bot,bot_sup_eq,sub_self,add_zero]
  strict := by
    intro x y hxy
    exact add_lt_add_of_lt_of_le (h.strict hxy)
      (sub_le_sub_right (h.mono (sup_le_sup_right hxy.le z)) _)
  submod x y := by
    have hj : x ⊔ z ⊔ (y ⊔ z) = x ⊔ y ⊔ z := by
      rw [sup_assoc,sup_left_comm z y,sup_idem,sup_assoc]
    have hm : (x ⊓ y) ⊔ z ≤ (x ⊔ z) ⊓ (y ⊔ z) :=
      le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _)
    have hs := h.submod (x ⊔ z) (y ⊔ z)
    rw [hj] at hs
    linarith [h.submod x y,h.mono hm]

theorem moment_test (z : L) (A : Flag L) :
    (h.testRank z).moment A = 2*h.moment A - ∫ s, h.overlap z (A s) ∂ray := by
  have he : (fun s => h.testRank z (A s)) =
      fun s => 2*h (A s) - h.overlap z (A s) := by
    funext s
    rw [h.overlap_comm]
    unfold testRank overlap
    ring
  unfold moment
  rw [he,integral_sub ((h.integrable_rank A).const_mul 2) (h.integrable_overlap z A),
    integral_const_mul]

variable {A B C : Flag L}

/-- Superadditivity against each single observation. -/
theorem comparison_row (hc : h.Splits A B C) (z : L) :
    (∫ s, h.overlap z (A s) ∂ray) + (∫ s, h.overlap z (B s) ∂ray) ≤
      ∫ s, h.overlap z (C s) ∂ray := by
  have ht := (h.testRank z).moment_le (A := A) (B := B) (C := C)
    (fun a b ha hb => (hc a b ha hb).2.1)
  rw [h.moment_test,h.moment_test,h.moment_test,h.moment_eq hc] at ht
  linarith

theorem comparison_pairing (hc : h.Splits A B C) (T : Flag L) :
    h.pairing A T + h.pairing B T ≤ h.pairing C T := by
  rw [h.pairing_columns A T,h.pairing_columns B T,h.pairing_columns C T,
    ← integral_add (h.integrable_rows T A) (h.integrable_rows T B)]
  exact integral_mono ((h.integrable_rows T A).add (h.integrable_rows T B))
    (h.integrable_rows T C) (fun s => h.comparison_row hc (T s))

theorem pairing_nonneg (A B : Flag L) : 0 ≤ h.pairing A B :=
  integral_nonneg (fun p => h.overlap_nonneg (A p.1) (B p.2))

/-- The quadratic has a double root at one. -/
private theorem radial {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : x+y = 2*z) (hpos : ∀ q : ℝ, 0 < q → 0 ≤ x*q^2+y-2*z*q) : x = y := by
  have hq (q : ℝ) (hp : 0 < q) : 0 ≤ (q-1)*(x*q-y) := by
    linarith [hpos q hp,congrArg (fun w => w*q) he]
  rcases lt_trichotomy x y with hlt | hxy | hgt
  · let d := (y-x)/(x+1)
    have hd : 0 < d := div_pos (sub_pos.mpr hlt) (by linarith)
    have hs : d*(x+1) = y-x := div_mul_cancel₀ _ (by linarith)
    have ht := hq (1+d) (by linarith)
    exact (not_lt_of_ge ht (mul_neg_of_pos_of_neg (by linarith) (by linarith))).elim
  · exact hxy
  let q := (x+y)/(2*x)
  have hx' : 0 < x := hy.trans_lt hgt
  have hp : 0 < q := div_pos (by linarith) (by linarith)
  have hlt : q < 1 := (div_lt_one (by linarith : 0 < 2*x)).mpr (by linarith)
  have he' : q*(2*x) = x+y := div_mul_cancel₀ _ (by positivity)
  exact (not_lt_of_ge (hq q hp)
    (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (by linarith))).elim

theorem split_norm (hc : h.Splits A B C) :
    h.pairing C C = h.pairing A A + h.pairing B B + 2*h.pairing A B := by
  have hn : 0 ≤ h.pairing A A + h.pairing B B + 2*h.pairing A B := by
    linarith [h.pairing_nonneg A A,h.pairing_nonneg B B,h.pairing_nonneg A B]
  apply radial (h.pairing_nonneg C C) hn (z := h.pairing A C + h.pairing B C)
  · have he : h.defect A B C =ᵐ[area] 0 := by
      filter_upwards [Quadrant.pos] with p hp
      exact (h.defect_zero_iff _ _ _ _ _).mpr (hc _ _ hp.1 hp.2)
    have hi := h.defect_identity A B C
    rw [integral_congr_ae he] at hi
    simp only [Pi.zero_apply,integral_zero] at hi
    linarith
  intro r hr
  have hi := h.defect_identity A B (C.dilate r hr)
  simp only [h.pairing_dilate_left,h.pairing_dilate_right] at hi
  have hp : 0 ≤ ∫ p, h.defect A B (C.dilate r hr) p ∂area :=
    integral_nonneg (fun p => h.defect_nonneg _ _ _ p)
  linarith

/-- The Euclidean comparison inequality holds at each existing intermediate point. -/
theorem comparison (T : Flag L) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hs : u+v=1) (hc : h.Between A B C u v) :
    h.distance C T ^ 2 ≤ u*h.distance A T ^ 2 + v*h.distance B T ^ 2 -
      u*v*h.distance A B ^ 2 := by
  have he := (h.between_iff A B C hu hv hs).mp hc
  have hp := h.comparison_pairing he T
  have hn := h.split_norm he
  simp only [h.pairing_dilate_left,h.pairing_dilate_right] at hp hn
  simp only [h.distance_sq, square,hn]
  rw [show v = 1-u by linarith] at hp ⊢
  linarith

/-- Even across missing fractions, two intermediate points have their
prescribed Euclidean distance. -/
theorem between_distance {D : Flag L} {u v w t : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hs : u+v=1) (ht : w+t=1)
    (hc : h.Between A B C u v) (hd : h.Between A B D w t) :
    h.distance C D = |u-w| * h.distance A B := by
  have hp := h.comparison D hu hv hs hc
  rw [hd.1, hd.2, show v=1-u by linarith, show t=1-w by linarith] at hp
  apply le_antisymm
  · apply (sq_le_sq₀ (h.distance_nonneg _ _) (mul_nonneg (abs_nonneg _) (h.distance_nonneg _ _))).mp
    rw [mul_pow,sq_abs]
    linarith
  have h1 := h.distance_triangle B D C
  have h2 := h.distance_triangle B C D
  rw [h.distance_comm D C,hc.2,hd.2] at h1
  rw [hc.2, hd.2] at h2
  rw [← abs_of_nonneg (h.distance_nonneg A B),← abs_mul]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Filtrations.Rank
