import Filtrations.Geometry.Pairing

/-!
# The defect identity for three flags

A nonnegative expression on the positive quadrant gives both the triangle
inequality and all of its equality conditions.
-/

noncomputable section
open MeasureTheory Set Filter

namespace Filtrations
open Quadrant

variable {L : Type*} [Lattice L] [BoundedOrder L]

private theorem same_on_left (A B C : Flag L) (t : ℝ) (ht : 0 < t) :
    ∃ d : ℝ, 0 < d ∧ d < t ∧ ∀ u ∈ Ioc (t - d) t,
      A u = A t ∧ B u = B t ∧ C u = C t := by
  obtain ⟨a, ⟨ha, hat⟩, ea⟩ := A.left t ht
  obtain ⟨b, ⟨_, hbt⟩, eb⟩ := B.left t ht
  obtain ⟨c, ⟨_, hct⟩, ec⟩ := C.left t ht
  let r := max (max a b) c
  have hr : r < t := max_lt (max_lt hat hbt) hct
  have h1 : a ≤ r := (le_max_left a b).trans (le_max_left ..)
  have h2 : b ≤ r := (le_max_right a b).trans (le_max_left ..)
  have h3 : c ≤ r := le_max_right _ _
  refine ⟨t - r, sub_pos.mpr hr, by linarith, ?_⟩
  intro u hu
  have hl : r < u := by linarith [hu.1]
  exact ⟨ea _ ⟨h1.trans_lt hl, hu.2⟩, eb _ ⟨h2.trans_lt hl, hu.2⟩,
    ec _ ⟨h3.trans_lt hl, hu.2⟩⟩

namespace Rank

variable (h : Rank L)

/-- Nonnegative terms at the three thresholds a, b and a + b. -/
def defect (A B C : Flag L) (p : ℝ × ℝ) : ℝ :=
  let a := p.1
  let b := p.2
  let s := a + b
  h.conditional (A a) (B b) (C s) + h.residual (C s) (A a ⊔ B b) +
    h.residual (A s) (C b) + h.residual (B s) (C a)

theorem defect_nonneg (A B C : Flag L) (p : ℝ × ℝ) : 0 ≤ h.defect A B C p :=
  add_nonneg (add_nonneg (add_nonneg (h.conditional_nonneg _ _ _) (h.residual_nonneg _ _))
    (h.residual_nonneg _ _)) (h.residual_nonneg _ _)

theorem defect_zero_iff (A B C : Flag L) (a b : ℝ) :
    h.defect A B C (a, b) = 0 ↔
      h.conditional (A a) (B b) (C (a + b)) = 0 ∧
      C (a + b) ≤ A a ⊔ B b ∧ A (a + b) ≤ C b ∧ B (a + b) ≤ C a := by
  dsimp only [defect]
  rw [add_eq_zero_iff_of_nonneg (add_nonneg (add_nonneg (h.conditional_nonneg _ _ _)
    (h.residual_nonneg _ _)) (h.residual_nonneg _ _)) (h.residual_nonneg _ _),
    add_eq_zero_iff_of_nonneg (add_nonneg (h.conditional_nonneg _ _ _) (h.residual_nonneg _ _))
      (h.residual_nonneg _ _),
    add_eq_zero_iff_of_nonneg (h.conditional_nonneg _ _ _) (h.residual_nonneg _ _)]
  simp only [residual_zero_iff, and_assoc]

theorem defect_expand (A B C : Flag L) (p : ℝ × ℝ) :
    h.defect A B C p =
      h.mass A p + h.mass B p + h.mass C p + h.kernel A B p -
      (h.kernel A C (p.1, p.1 + p.2) + h.kernel A C (p.1 + p.2, p.2)) -
      (h.kernel C B (p.1, p.1 + p.2) + h.kernel C B (p.1 + p.2, p.2)) := by
  dsimp only [defect, mass, kernel]
  rw [← h.split_defect, h.overlap_comm (C p.1), h.overlap_comm (C (p.1 + p.2))]
  unfold residual overlap
  ring

/-- The values at a jump agree with nearby values to the left.
Thus equality almost everywhere gives equality at every positive pair. -/
theorem defect_of_ae (A B C : Flag L) (hz : h.defect A B C =ᵐ[area] 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : h.defect A B C (a, b) = 0 := by
  obtain ⟨da, hda, hda', ea⟩ := same_on_left A B C a ha
  obtain ⟨db, hdb, hdb', eb⟩ := same_on_left A B C b hb
  obtain ⟨ds, hds, _, es⟩ := same_on_left A B C (a+b) (add_pos ha hb)
  let d := min (min da db) (ds / 2)
  have hd : 0 < d := lt_min (lt_min hda hdb) (half_pos hds)
  have h1 : d ≤ da := (min_le_left ..).trans (min_le_left ..)
  have h2 : d ≤ db := (min_le_left ..).trans (min_le_right ..)
  have h3 : d ≤ ds / 2 := min_le_right _ _
  have hrect := rectangle_pos (x := a-d) (y := b-d) (a := a) (b := b)
    (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨⟨u,v⟩, ⟨⟨hul, hur⟩, ⟨hvl, hvr⟩⟩, huv⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hrect.ne' (ae_restrict_of_ae hz)
  change a - d < u at hul
  change b - d < v at hvl
  change u ≤ a at hur
  change v ≤ b at hvr
  have va := ea u ⟨by linarith, hur⟩
  have vb := eb v ⟨by linarith, hvr⟩
  have vs := es (u+v) ⟨by linarith, add_le_add hur hvr⟩
  change h.defect A B C (u, v) = 0 at huv
  dsimp only [defect] at huv ⊢
  rwa [va.1, va.2.2, vb.2.1, vb.2.2, vs.1, vs.2.1, vs.2.2] at huv

theorem integrable_defect (A B C : Flag L) : Integrable (h.defect A B C) area := by
  have he := funext (h.defect_expand A B C)
  rw [he]
  exact (((((h.integrable_mass A).add (h.integrable_mass B)).add (h.integrable_mass C)).add
    (h.integrable_kernel A B)).sub ((h.integrable_upper A C).add (h.integrable_lower A C))).sub
    ((h.integrable_upper C B).add (h.integrable_lower C B))

theorem defect_identity (A B C : Flag L) :
    2 * (∫ p, h.defect A B C p ∂area) =
    h.pairing A A + h.pairing B B + h.pairing C C + 2 * h.pairing A B -
      2 * h.pairing A C - 2 * h.pairing B C := by
  have hsum := (((h.integrable_mass A).add (h.integrable_mass B)).add
    (h.integrable_mass C)).add (h.integrable_kernel A B)
  have hac := (h.integrable_upper A C).add (h.integrable_lower A C)
  have hcb := (h.integrable_upper C B).add (h.integrable_lower C B)
  erw [funext (h.defect_expand A B C), integral_sub (hsum.sub hac) hcb, integral_sub hsum hac,
    integral_add (((h.integrable_mass A).add (h.integrable_mass B)).add (h.integrable_mass C))
      (h.integrable_kernel A B),
    integral_add ((h.integrable_mass A).add (h.integrable_mass B)) (h.integrable_mass C),
    integral_add (h.integrable_mass A) (h.integrable_mass B),
    integral_add (h.integrable_upper A C) (h.integrable_lower A C),
    integral_add (h.integrable_upper C B) (h.integrable_lower C B),
    ← h.pairing_split, ← h.pairing_split, h.pairing_comm C B,
    h.pairing_self A, h.pairing_self B, h.pairing_self C]
  unfold pairing
  ring

/-- The variational form of the triangle inequality, with its exact remainder. -/
theorem weighted_identity (A B C : Flag L) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hs : u + v = 1) :
    u * h.square A C + v * h.square B C - u * v * h.square A B =
      2 * (∫ p, h.defect (A.dilate u hu) (B.dilate v hv) C p ∂area) := by
  rw [h.defect_identity]
  simp only [square, h.pairing_dilate_left, h.pairing_dilate_right]
  rw [show v = 1 - u by linarith]
  ring

theorem weighted_inequality (A B C : Flag L) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hs : u + v = 1) :
    u * v * h.square A B ≤ u * h.square A C + v * h.square B C := by
  rw [← sub_nonneg, h.weighted_identity A B C hu hv hs]
  exact mul_nonneg (by norm_num) (integral_nonneg (h.defect_nonneg _ _ _))

theorem weighted_equality_iff (A B C : Flag L) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hs : u + v = 1) :
    u * h.square A C + v * h.square B C = u * v * h.square A B ↔
      ∀ a b : ℝ, 0 < a → 0 < b → h.defect (A.dilate u hu) (B.dilate v hv) C (a, b) = 0 := by
  let D := h.defect (A.dilate u hu) (B.dilate v hv) C
  rw [← sub_eq_zero, h.weighted_identity A B C hu hv hs, mul_eq_zero,
    or_iff_right (by norm_num : (2:ℝ) ≠ 0)]
  have hn : 0 ≤ᵐ[area] D := Eventually.of_forall (h.defect_nonneg _ _ _)
  rw [integral_eq_zero_iff_of_nonneg_ae hn (h.integrable_defect _ _ _)]
  constructor
  · exact fun hz a b ha hb => h.defect_of_ae _ _ _ hz ha hb
  · intro hz
    filter_upwards [Quadrant.pos] with p hp
    exact hz p.1 p.2 hp.1 hp.2

end Rank
end Filtrations
