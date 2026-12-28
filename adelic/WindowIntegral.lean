import RankWindow

/-!
# A monotone bound for each secant determines the integral

Bisect the interval. The two error bounds add up to
half of the first bound. This argument allows jumps.
-/

noncomputable section
open Set Filter Topology MeasureTheory intervalIntegral

namespace HeightGeometry.Windows
variable {F d : ℝ → ℝ}

def Bounds (F d : ℝ → ℝ) : Prop :=
  ∀ ⦃a b : ℝ⦄, a < b → (b-a)*d b ≤ F a - F b ∧ F a - F b ≤ (b-a)*d a

namespace Bounds
variable (h : Bounds F d)
include h

theorem anti : Antitone d := by
  intro a b le
  rcases le.eq_or_lt with rfl|lt
  · exact le_rfl
  exact le_of_mul_le_mul_left ((h lt).1.trans (h lt).2) (sub_pos.mpr lt)

theorem error {a b : ℝ} (lt : a < b) (n : ℕ) :
    2^n * |(∫ t in a..b, d t) - (F a - F b)| ≤ (b-a)*(d a - d b) := by
  have k := h.anti
  induction n generalizing a b with
  | zero =>
    have lo := integral_mono_on (f := fun _ => d b) lt.le
      intervalIntegrable_const (k.intervalIntegrable (μ := volume)) (fun _ w => k w.2)
    have hi := integral_mono_on (g := fun _ => d a) lt.le
      (k.intervalIntegrable (μ := volume)) intervalIntegrable_const (fun _ w => k w.1)
    rw [intervalIntegral.integral_const,smul_eq_mul] at lo hi
    rw [pow_zero,one_mul,abs_le]
    constructor <;> linarith only [lo,hi,(h lt).1,(h lt).2]
  | succ n ih =>
    let c := (a+b)/2
    have ac : a < c := by unfold c; linarith
    have cb : c < b := by unfold c; linarith
    let err (x y : ℝ) := (∫ t in x..y, d t) - (F x - F y)
    have e : err a b = err a c + err c b := by
      unfold err
      rw [← integral_add_adjacent_intervals (b := c) k.intervalIntegrable k.intervalIntegrable]
      ring
    change 2^(n+1) * |err a b| ≤ _
    rw [e,pow_succ]
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : (0:ℝ) ≤ 2^n*2)).trans
    have w := add_le_add (ih ac) (ih cb)
    have v : (c-a)*(d a-d c)+(b-c)*(d c-d b) = (b-a)*(d a-d b)/2 := by
      unfold c
      ring
    rw [v] at w
    unfold err
    linarith only [w]

theorem integral {a b : ℝ} (le : a ≤ b) :
    (∫ t in a..b, d t) = F a - F b := by
  rcases le.eq_or_lt with rfl|lt
  · simp
  by_contra ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,w⟩ := pow_unbounded_of_one_lt ((b-a)*(d a-d b)/
    |(∫ t in a..b, d t)-(F a - F b)|) (by norm_num : (1:ℝ) < 2)
  exact (h.error lt n).not_gt ((div_lt_iff₀ pos).mp w)

end Bounds
end HeightGeometry.Windows
