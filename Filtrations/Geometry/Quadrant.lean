import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-!
# Integration on the positive quadrant

The diagonal cuts the quadrant into two copies of itself. The formulas
below keep the boundary convention independent of the flag representatives.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace Filtrations.Quadrant

abbrev ray : Measure ℝ := volume.restrict (Ioi 0)

abbrev area : Measure (ℝ × ℝ) := ray.prod ray

theorem pos : ∀ᵐ p ∂area, 0 < p.1 ∧ 0 < p.2 := by
  unfold area ray
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)

theorem rectangle_pos {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : x < a) (hb : y < b) :
    0 < area (Ioc x a ×ˢ Ioc y b) := by
  have ray_pos {s t : ℝ} (hs : 0 ≤ s) (ht : s < t) : 0 < ray (Ioc s t) := by
    have hsub : Ioc s t ⊆ Ioi 0 := fun _ h => hs.trans_lt h.1
    rw [ray, Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left hsub,
      Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)
  rw [area, Measure.prod_prod]
  exact ENNReal.mul_pos (ray_pos hx ha).ne' (ray_pos hy hb).ne'

theorem integrable_box {f : ℝ × ℝ → ℝ} (hf : Measurable f) {r s M : ℝ}
    (hb : ∀ p, |f p| ≤ M)
    (he : ∀ p, 0 < p.1 → 0 < p.2 → r < p.1 ∨ s < p.2 → f p = 0) :
    Integrable f area := by
  let box := Ioc 0 r ×ˢ Ioc 0 s
  have fin (t : ℝ) : ray (Ioc 0 t) < ⊤ := by
    refine lt_of_le_of_lt (Measure.restrict_le_self _) ?_
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hbox : area box < ⊤ := by
    rw [area, Measure.prod_prod]
    exact ENNReal.mul_lt_top (fin r) (fin s)
  have hi : Integrable (box.indicator fun _ => M) area :=
    (integrable_indicator_iff (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
      (integrableOn_const.mpr (Or.inr hbox))
  refine hi.mono' hf.aestronglyMeasurable ?_
  filter_upwards [pos] with p hp
  rw [Real.norm_eq_abs]
  by_cases h : p ∈ box
  · rw [indicator_of_mem h]
    exact hb p
  · have hout : r < p.1 ∨ s < p.2 := by
      by_contra! ht
      exact h ⟨⟨hp.1, ht.1⟩, ⟨hp.2, ht.2⟩⟩
    rw [indicator_of_not_mem h, he _ hp.1 hp.2 hout, abs_zero]

theorem integral_swap (f : ℝ × ℝ → ℝ) :
    (∫ p, f p.swap ∂area) = ∫ p, f p ∂area :=
  (Measure.measurePreserving_swap (μ := ray) (ν := ray)).integral_comp
    (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ).measurableEmbedding f

theorem integral_ray_div (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    (∫ t, f (t / c) ∂ray) = c * ∫ t, f t ∂ray := by
  have he : (Ioi (0 : ℝ)).indicator (fun t => f (t / c)) =
      fun t => (Ioi (0 : ℝ)).indicator f (t / c) := by
    ext t
    simp [Set.indicator, div_pos_iff_of_pos_right hc]
  unfold ray
  rw [← integral_indicator measurableSet_Ioi, he, Measure.integral_comp_div, abs_of_pos hc,
    integral_indicator measurableSet_Ioi, smul_eq_mul]

theorem integral_shift (f : ℝ → ℝ) (a : ℝ) :
    (∫ t in Ioi a, f t) = ∫ b, f (a + b) ∂ray := by
  have himage : (fun t => a + t) '' Ioi (0 : ℝ) = Ioi a := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact lt_add_of_pos_right a (show 0 < u from hu)
    · intro ht
      exact ⟨t - a, sub_pos.mpr (show a < t from ht), by ring⟩
  rw [← himage]
  exact (measurePreserving_add_left volume a).setIntegral_image_emb
    (Homeomorph.addLeft a).toMeasurableEquiv.measurableEmbedding f (Ioi 0)

private theorem upper_section (f : ℝ × ℝ → ℝ) (a : ℝ) (ha : 0 < a) :
    (∫ b, {p : ℝ × ℝ | p.1 < p.2}.indicator f (a, b) ∂ray) =
    ∫ b, f (a, a + b) ∂ray := by
  have he : (fun b => {p : ℝ × ℝ | p.1 < p.2}.indicator f (a, b)) =
      (Ioi a).indicator (fun b => f (a, b)) := by ext b; rfl
  rw [he, ray, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right ha.le]
  exact integral_shift (fun b => f (a, b)) a

private theorem lower_section (f : ℝ × ℝ → ℝ) (b : ℝ) (hb : 0 < b) :
    (∫ a, {p : ℝ × ℝ | p.2 ≤ p.1}.indicator f (a, b) ∂ray) =
    ∫ a, f (a + b, b) ∂ray := by
  have he : (fun a => {p : ℝ × ℝ | p.2 ≤ p.1}.indicator f (a, b)) =
      (Ici b).indicator (fun a => f (a, b)) := by ext a; rfl
  have hsub : Ici b ⊆ Ioi 0 := fun _ h => hb.trans_le h
  rw [he, ray, setIntegral_indicator measurableSet_Ici, inter_eq_self_of_subset_right hsub,
    integral_Ici_eq_integral_Ioi, integral_shift (fun a => f (a, b))]
  simp only [add_comm b]

/-- Split an integral along the diagonal and translate the two half-lines. -/
theorem split {f : ℝ × ℝ → ℝ} (hf : Integrable f area)
    (hu : Integrable (fun p : ℝ × ℝ => f (p.1, p.1 + p.2)) area)
    (hl : Integrable (fun p : ℝ × ℝ => f (p.1 + p.2, p.2)) area) :
    (∫ p, f p ∂area) =
      (∫ p, f (p.1, p.1 + p.2) ∂area) + ∫ p, f (p.1 + p.2, p.2) ∂area := by
  let u := {p : ℝ × ℝ | p.1 < p.2}
  let l := {p : ℝ × ℝ | p.2 ≤ p.1}
  have iu := hf.indicator (show MeasurableSet u from measurableSet_lt measurable_fst measurable_snd)
  have il := hf.indicator (show MeasurableSet l from measurableSet_le measurable_snd measurable_fst)
  have he : f = (u.indicator f) + (l.indicator f) := by
    ext p
    rcases lt_or_ge p.1 p.2 with hp | hp
    · simp [u, l, Set.indicator, hp, not_le.mpr hp]
    · simp [u, l, Set.indicator, hp, not_lt.mpr hp]
  calc
    _ = (∫ p, u.indicator f p ∂area) + ∫ p, l.indicator f p ∂area := by
      rw [← integral_add iu il]
      exact congrArg (fun g => ∫ p, g p ∂area) he
    _ = _ := by
      rw [integral_prod _ iu, integral_prod_symm _ il, integral_prod _ hu, integral_prod_symm _ hl]
      congr 1
      · exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun a ha =>
          upper_section f a ha)
      · exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun b hb =>
          lower_section f b hb)

end Filtrations.Quadrant
