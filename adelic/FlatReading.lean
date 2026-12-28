import FlatCut

/-!
# Exact level probabilities

The exceptional cuts at plus or minus infinity have zero
probability. Thus the real random variable recovers the
dimension of every step, including at a jump.
-/

noncomputable section
open MeasureTheory ProbabilityTheory MetricLattice CompleteMetricLattice RealFiltration
  Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

universe u
namespace HeightGeometry.FlatLaw

variable {L : Type u} [CompleteMetricLattice L] {D : Sublattice L}
  {Ω : Type*} [MeasurableSpace Ω] {E : L → Set Ω}
  {V J A B : L}
variable {P : Measure Ω} [IsProbabilityMeasure P] {x y : RealFiltration L}
  {a b : ℝ}

private theorem vanish {S : Set Ω} {c : ℝ} (bd : ∀ r : ℝ, 0 < r → P.real S * r^2 ≤ c) :
    P S = 0 := by
  rw [← measureReal_eq_zero_iff]
  by_contra ne
  have pos := lt_of_le_of_ne (measureReal_nonneg (μ := P) (s := S)) (Ne.symm ne)
  have large : Tendsto (fun r : ℝ => P.real S * r^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).const_mul_atTop pos
  obtain ⟨r,lo,hi⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (large.eventually (eventually_gt_atTop c))).exists
  exact hi.not_ge (bd r lo)

namespace Law

theorem finite_cut (h : Law D P E) (hx : x.StepsIn D) (one : val (⊤ : L) = 1) :
    ∀ᵐ ω ∂P, cut E x ω ≠ ⊤ ∧ cut E x ω ≠ ⊥ := by
  have high : P {ω | cut E x ω = ⊤} = 0 := by
    apply vanish (c := ‖x‖^2)
    intro r pos
    have small : P.real {ω | cut E x ω = ⊤} ≤ tail x.step r := by
      rw [tail_eq,ite_eq_right_iff.mpr (fun hle => (pos.not_ge hle).elim),
        ← h.mass (hx r),measureReal_congr (h.cut_step hx r)]
      exact measureReal_mono fun ω (eq : cut E x ω = ⊤) => (le_top : (r:EReal) ≤ ⊤).trans_eq eq.symm
    exact (mul_le_mul_of_nonneg_right small (sq_nonneg r)).trans (x.tail_mul_sq_le r)
  have low : P {ω | cut E x ω = ⊥} = 0 := by
    apply vanish (c := ‖x‖^2)
    intro r pos
    have small : P.real {ω | cut E x ω = ⊥} ≤ tail x.step (-r) := by
      rw [tail_eq,ite_eq_left (neg_nonpos.mpr pos.le),one,
        ← h.mass (hx (-r)),measureReal_congr (h.cut_step hx (-r)),
        ← probReal_univ (μ := P),← measureReal_compl
          (measurableSet_le measurable_const (h.measurable_cut x))]
      exact measureReal_mono fun ω (eq : cut E x ω = ⊥) (ge : ((-r:ℝ):EReal) ≤ cut E x ω) =>
        (EReal.bot_lt_coe _).not_ge (ge.trans_eq eq)
    rw [← neg_sq r]
    exact (mul_le_mul_of_nonneg_right small (sq_nonneg _)).trans (x.tail_mul_sq_le (-r))
  apply Eventually.and
  · simpa only [ae_iff,ne_eq,not_not] using high
  simpa only [ae_iff,ne_eq,not_not] using low

theorem level (h : Law D P E) (hx : x.StepsIn D) (one : val (⊤ : L) = 1) (a : ℝ) :
    E (x.step a) =ᵐ[P] {ω | a ≤ read E x ω} := by
  apply (h.cut_step hx a).trans
  filter_upwards [h.finite_cut hx one] with ω ok
  simp only [read,← EReal.coe_le_coe_iff (x := a),EReal.coe_toReal ok.1 ok.2]

theorem tail_mass (h : Law D P E) (hx : x.StepsIn D) (one : val (⊤ : L) = 1) (a : ℝ) :
    P.real {ω | a ≤ read E x ω} = val (x.step a) :=
  (measureReal_congr (h.level hx one a)).symm.trans (h.mass (hx a))

end Law
end HeightGeometry.FlatLaw
