import Filtrations.Geometry.Interpolation

/-!
# First moments of filtrations

A moving lower limit turns a comparison on each diagonal into a bound
for the integral of the rank.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace Filtrations.Rank
open Quadrant
variable {L : Type*} [Lattice L] [BoundedOrder L] (h : Rank L)

def moment (A : Flag L) : ℝ := ∫ s, h (A s) ∂ray

theorem overlap_top (x : L) : h.overlap ⊤ x = h x := by
  rw [h.overlap_comm,h.overlap_of_le le_top]

theorem integrable_overlap (x : L) (A : Flag L) :
    Integrable (fun t => h.overlap x (A t)) ray := by
  obtain ⟨r,hr⟩ := A.ends
  have hf : ray (Ioc 0 r) < ⊤ := by
    refine lt_of_le_of_lt (Measure.restrict_le_self _) ?_
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hi : Integrable ((Ioc 0 r).indicator fun _ => h x) ray :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const.mpr (Or.inr hf))
  have hm : Measurable (fun t => h.overlap x (A t)) :=
    A.measurable_pair A (fun _ y => h.overlap x y) measurable_id measurable_id
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (h.overlap_nonneg _ _)]
  rcases le_or_gt t r with htr | htr
  · rw [indicator_of_mem (show t ∈ Ioc 0 r from ⟨ht,htr⟩)]
    exact h.overlap_le_left _ _
  rw [indicator_of_not_mem (show t ∉ Ioc 0 r from fun hm => not_le_of_gt htr hm.2),
    hr _ htr,h.overlap_bot_right]

theorem integrable_rank (A : Flag L) : Integrable (fun t => h (A t)) ray := by
  simpa only [h.overlap_top] using h.integrable_overlap ⊤ A

theorem moment_dilate (A : Flag L) {u : ℝ} (hu : 0 < u) :
    h.moment (A.dilate u hu) = u * h.moment A :=
  integral_ray_div (fun t => h (A t)) hu

theorem pairing_rows (A B : Flag L) :
    h.pairing A B = ∫ a, (∫ b, h.overlap (A a) (B b) ∂ray) ∂ray :=
  integral_prod _ (h.integrable_kernel A B)

theorem pairing_columns (A B : Flag L) :
    h.pairing A B = ∫ b, (∫ a, h.overlap (B b) (A a) ∂ray) ∂ray := by
  rw [h.pairing_comm, h.pairing_rows]

theorem integrable_rows (A B : Flag L) :
    Integrable (fun a => ∫ b, h.overlap (A a) (B b) ∂ray) ray :=
  (h.integrable_kernel A B).integral_prod_left

private theorem integrable_shift (x : L) (A : Flag L) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun b => h.overlap x (A (a+b))) ray := by
  have hsub : (fun b => a+b) '' Ioi (0:ℝ) ⊆ Ioi 0 := by
    rintro _ ⟨b,hb,rfl⟩
    exact add_pos_of_nonneg_of_pos ha hb
  have ho : IntegrableOn (fun t => h.overlap x (A t)) (Ioi 0) volume :=
    h.integrable_overlap x A
  have he := (measurePreserving_add_left volume a).integrableOn_image
    (Homeomorph.addLeft a).toMeasurableEquiv.measurableEmbedding
    (f := fun t => h.overlap x (A t)) (s := Ioi (0 : ℝ))
  exact he.mp (ho.mono_set hsub)

/-- Potential at position a for an observation x on the first flag. -/
def potential (B C : Flag L) (a : ℝ) (x : L) : ℝ :=
  (∫ s in Ioi a, h.overlap x (C s)) - ∫ b, h.overlap x (B b) ∂ray

theorem potential_eq (B C : Flag L) {a : ℝ} (ha : 0 ≤ a) (x : L) :
    h.potential B C a x =
      ∫ b, (h.overlap x (C (a+b)) - h.overlap x (B b)) ∂ray := by
  rw [potential, integral_shift, integral_sub (h.integrable_shift x C ha)
    (h.integrable_overlap x B)]

theorem potential_bot (B C : Flag L) (a : ℝ) : h.potential B C a ⊥ = 0 := by
  simp [potential]

theorem potential_zero (B C : Flag L) : h.potential B C 0 ⊤ = h.moment C - h.moment B := by
  simp [potential,h.overlap_top,moment,ray]

private theorem tail_diff {f : ℝ → ℝ} (hf : Integrable f ray) {a t : ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) :
    (∫ s in Ioi a, f s) - (∫ s in Ioi t, f s) = ∫ s in Ioc a t, f s := by
  have hi : IntegrableOn f (Ioi 0) volume := hf
  have he := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hi.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha)))
    (hi.mono_set (Ioi_subset_Ioi (ha.trans hat)))
  rw [Ioc_union_Ioi_eq_Ioi hat] at he
  linarith

theorem moment_diff (A : Flag L) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    (∫ s in Ioi a, h (A s)) - (∫ s in Ioi t, h (A s)) =
      ∫ s in Ioc a t, h (A s) := tail_diff (h.integrable_rank A) ha hat

theorem potential_diff (B C : Flag L) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (x : L) :
    h.potential B C a x - h.potential B C t x = ∫ s in Ioc a t, h.overlap x (C s) := by
  rw [potential,potential,sub_sub_sub_cancel_right]
  exact tail_diff (h.integrable_overlap x C) ha hat

theorem potential_compare (B C : Flag L) {a : ℝ} (ha : 0 ≤ a) {x y : L}
    (ht : ∀ b : ℝ, 0 < b → h.overlap x (C (a+b)) - h.overlap x (B b) ≤
      h.overlap y (C (a+b)) - h.overlap y (B b)) :
    h.potential B C a x ≤ h.potential B C a y := by
  rw [h.potential_eq B C ha,h.potential_eq B C ha]
  exact setIntegral_mono_on
    ((h.integrable_shift x C ha).sub (h.integrable_overlap x B))
    ((h.integrable_shift y C ha).sub (h.integrable_overlap y B)) measurableSet_Ioi ht

theorem bound_slice {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    {f : ℝ → ℝ} (hi : Integrable f ray) {x y : ℝ} (hlo : ∀ s ∈ Ioc a t, x ≤ f s)
    (hhi : ∀ s ∈ Ioc a t, f s ≤ y) :
    (t-a)*x ≤ (∫ s in Ioc a t, f s) ∧ (∫ s in Ioc a t, f s) ≤ (t-a)*y := by
  have hfi : IntegrableOn f (Ioi 0) volume := hi
  have hf := hfi.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha) : Ioc a t ⊆ Ioi 0)
  have hconst (r : ℝ) : IntegrableOn (fun _ => r) (Ioc a t) volume := by
    apply integrableOn_const.mpr
    right
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have h1 := setIntegral_mono_on (hconst x) hf measurableSet_Ioc hlo
  have h2 := setIntegral_mono_on hf (hconst y) measurableSet_Ioc hhi
  rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hat),smul_eq_mul] at h1 h2
  exact ⟨h1,h2⟩

end Filtrations.Rank
