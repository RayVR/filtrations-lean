import Mathlib

/-!
# Identification by bounds on increments

If the two bounds for a difference quotient agree in the
limit, the derivative follows. A vanishing limit at minus
infinity fixes the additive constant.
-/

noncomputable section
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal

namespace HeightGeometry.Lines

variable {a b : ℝ}


theorem by_increments {f F : ℝ → ℝ} (hf : Tendsto f atBot (𝓝 0))
    (hF : Tendsto F atBot (𝓝 0)) (der : ∀ s, HasDerivAt F (F s) s)
    (bound : ∀ s t, s < t → (t-s)*F s ≤ f t-f s ∧ f t-f s ≤ (t-s)*F t) :
    f = F := by
  have df (s : ℝ) : HasDerivAt f (F s) s := by
    rw [hasDerivAt_iff_tendsto_slope]
    have lim : Tendsto F (𝓝[≠] s) (𝓝 (F s)) :=
      (der s).continuousAt.continuousWithinAt
    have both : ∀ᶠ t in 𝓝[≠] s,
        min (F s) (F t) ≤ slope f s t ∧ slope f s t ≤ max (F s) (F t) := by
      filter_upwards [self_mem_nhdsWithin] with t ne
      rw [slope_def_field]
      rcases lt_or_gt_of_ne (show t ≠ s from ne) with lt|lt
      · obtain ⟨lo,hi⟩ := bound t s lt
        refine ⟨(min_le_right _ _).trans ((le_div_iff_of_neg (sub_neg.mpr lt)).mpr ?_),
          ((div_le_iff_of_neg (sub_neg.mpr lt)).mpr ?_).trans (le_max_left _ _)⟩
        · linarith only [lo]
        linarith only [hi]
      obtain ⟨lo,hi⟩ := bound s t lt
      exact ⟨(min_le_left _ _).trans ((le_div_iff₀' (sub_pos.mpr lt)).mpr lo),
        ((div_le_iff₀' (sub_pos.mpr lt)).mpr hi).trans (le_max_right _ _)⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_const_nhds (x := F s)).min lim)
      (by simpa using (tendsto_const_nhds (x := F s)).max lim)
      (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)
  have zd (s : ℝ) : HasDerivAt (f-F) 0 s := by simpa using (df s).sub (der s)
  funext s
  have const (t : ℝ) : (f-F) s = (f-F) t :=
    is_const_of_deriv_eq_zero (fun u => (zd u).differentiableAt) (fun u => (zd u).deriv) s t
  have lim : Tendsto (fun _ : ℝ => (f-F) s) atBot (𝓝 0) := by
    rw [show (fun _ : ℝ => (f-F) s) = f-F from funext const]
    simpa only [sub_self] using! hf.sub hF
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds lim)

end HeightGeometry.Lines
