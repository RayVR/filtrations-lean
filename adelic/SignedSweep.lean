import WindowIntegral

/-!
# The signed integral over the whole line

Subtract the full output rank on the negative half.
The positive and negative parts have separate finite costs.
-/

noncomputable section
open Set Filter Topology MeasureTheory intervalIntegral

namespace HeightGeometry.Windows
variable {F d : ℝ → ℝ}

variable {r L : ℝ}

def centered (r : ℝ) (d : ℝ → ℝ) (t : ℝ) := d t - if t ≤ 0 then r else 0

namespace Bounds
variable (h : Bounds F d)
include h

theorem positive (lo : ∀ x, 0 ≤ d x) (hi : Tendsto (fun m : ℕ => F m) atTop (𝓝 0)) :
    IntegrableOn d (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), d t) = F 0 := by
  have lim : Tendsto (fun m : ℕ => ∫ t in (0:ℝ)..m, d t) atTop (𝓝 (F 0)) := by
    simp_rw [h.integral (Nat.cast_nonneg _)]
    simpa only [sub_zero] using tendsto_const_nhds (x := F 0) |>.sub hi
  have int : IntegrableOn d (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto (F 0) 0
      (fun _ => h.anti.intervalIntegrable.1)
      (tendsto_natCast_atTop_atTop (R := ℝ)) ?_
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (lo _)]
    exact lim
  exact ⟨int,tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 int
    (tendsto_natCast_atTop_atTop (R := ℝ))) lim⟩

theorem negative (up : ∀ x, d x ≤ r)
    (bot : Tendsto (fun m : ℕ => F (-m) - m*r) atTop (𝓝 L)) :
    IntegrableOn (fun t => r - d t) (Iic 0) ∧
      (∫ t in Iic (0:ℝ), r - d t) = F 0 - L := by
  have eq (m : ℕ) :
      (∫ t in (-(m:ℝ))..0, r - d t) = F 0 - (F (-m) - m*r) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const h.anti.intervalIntegrable,
      intervalIntegral.integral_const,smul_eq_mul,h.integral (by simp)]
    ring
  have lim : Tendsto (fun m : ℕ => ∫ t in (-(m:ℝ))..0, r - d t) atTop (𝓝 (F 0 - L)) := by
    simp_rw [eq]
    exact tendsto_const_nhds.sub bot
  have ht : Tendsto (fun m : ℕ => -(m:ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have int : IntegrableOn (fun t => r - d t) (Iic 0) := by
    refine integrableOn_Iic_of_intervalIntegral_norm_tendsto (F 0 - L) 0
      (fun _ => (intervalIntegrable_const.sub h.anti.intervalIntegrable).1) ht ?_
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (up _))]
    exact lim
  exact ⟨int,tendsto_nhds_unique (intervalIntegral_tendsto_integral_Iic 0 int ht) lim⟩

theorem signed (ran : ∀ x, d x ∈ Icc 0 r)
    (hi : Tendsto (fun m : ℕ => F m) atTop (𝓝 0))
    (bot : Tendsto (fun m : ℕ => F (-m) - m*r) atTop (𝓝 L)) :
    Integrable (centered r d) ∧ (∫ t, centered r d t) = L := by
  obtain ⟨ip,ep⟩ := h.positive (fun x => (ran x).1) hi
  obtain ⟨in',en⟩ := h.negative (fun x => (ran x).2) bot
  have dec : centered r d =
      (Ioi (0:ℝ)).indicator d - (Iic (0:ℝ)).indicator (fun t => r - d t) := by
    funext t
    rcases lt_or_ge 0 t with lt|le
    · simp [centered,lt,lt.not_ge]
    simp [centered,le,le.not_gt]
  have u := ip.integrable_indicator measurableSet_Ioi
  have v := in'.integrable_indicator measurableSet_Iic
  rw [dec]
  refine ⟨u.sub v,?_⟩
  simp only [Pi.sub_apply]
  rw [MeasureTheory.integral_sub u v,MeasureTheory.integral_indicator measurableSet_Ioi,
    MeasureTheory.integral_indicator measurableSet_Iic,ep,en]
  ring

end Bounds
end HeightGeometry.Windows
