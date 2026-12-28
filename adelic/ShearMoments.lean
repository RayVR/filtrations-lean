import ShearPrimitive

/-!
# Tilted line integrals determine moments

Integrate the nth moment up to a fixed intercept. The
derivative in the tilt is the next moment on that line.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped NNReal ENNReal

namespace HeightGeometry.Lines

variable {F G : ℝ → ℝ → ℝ} {C D a b t : ℝ}


def lineMoment (F : ℝ → ℝ → ℝ) (n : ℕ) (t s : ℝ) : ℝ := ∫ r, r^n * F (s+t*r) r

theorem Decays.next (h : Decays F C) (n : ℕ) (s : ℝ) (ht : |t| < 1/2) :
    HasDerivAt (fun w => ∫ u in Iic s, lineMoment F n w u) (lineMoment F (n+1) t s) t := by
  let A (w r : ℝ) := ∫ u in Iic s, r^n * F (u+w*r) r
  let B (w r : ℝ) := r^(n+1) * F (s+w*r) r
  obtain ⟨q,tq,qh⟩ := exists_between ht
  let S := {w : ℝ | |w| < q}
  have mem : S ∈ 𝓝 t := (isOpen_lt continuous_abs continuous_const).mem_nhds tq
  have hi (w : ℝ) (hw : w ∈ S) : Integrable (A w) :=
    (h.halfplane s n (lt_trans hw qh)).integral_prod_right
  have meas : ∀ᶠ w in 𝓝 t, AEStronglyMeasurable (A w) volume :=
    by filter_upwards [mem] with w hw; exact (hi w hw).aestronglyMeasurable
  have dom := (decay_int (sub_pos.mpr qh) (n+1)).const_mul (exp (s+C))
  have der := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := B) mem meas (hi t tq) (h.power_int s (n+1) ht).aestronglyMeasurable
    (.of_forall fun r w hw => h.power_bound s r (n+1)
      (t := w) (a := 1/2-q) (by change |w| < q at hw; linarith only [hw]))
    dom (.of_forall fun r w _ => h.moving n r s w)
  refine der.2.congr_of_eventuallyEq ?_
  filter_upwards [mem] with w hw
  exact integral_integral_swap (f := fun u r => r^n * F (u+w*r) r)
    (h.halfplane s n (lt_trans hw qh))

theorem moments (h : Decays F C) (g : Decays G D)
    (same : ∀ t : ℝ, |t| < 1/2 → ∀ s : ℝ, (∫ r, F (s+t*r) r) = ∫ r, G (s+t*r) r)
    (n : ℕ) : ∀ w : ℝ, |w| < 1/2 → lineMoment F n w = lineMoment G n w := by
  induction n with
  | zero =>
    intro w hw
    funext s
    simpa only [lineMoment,pow_zero,one_mul] using same w hw s
  | succ n ih =>
    intro w hw
    funext s
    apply (h.next n s hw).unique
    refine (g.next n s hw).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hw] with v hv
    rw [ih v hv]

end HeightGeometry.Lines
