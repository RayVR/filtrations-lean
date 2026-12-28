import Filtrations.Information.Resampling
import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# Shannon entropy as a submodular rank

On a finite space with strictly positive atom masses, the exact slack in
submodularity is a weighted sum of the nonnegative KL function. This also
identifies the equality case, including empty intersections of cells.
-/

noncomputable section
open Classical Finset Real InformationTheory

namespace Filtrations.Observation

variable {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)

/-- Within each cell of T, the two cell probabilities multiply. -/
def IndependentGiven (X Y T : Observation Ω) : Prop :=
  ∀ a b, T.same a b →
    joint p X Y a b * T.mass p a = X.mass p a * Y.mass p b

variable (hp : ∀ i, 0 < p i)
include hp

theorem log_ratio (X Y T : Observation Ω) (i : Ω) :
    log (ratio p X Y T i i) = log ((X ⊔ Y).mass p i) + log (T.mass p i) -
      (log (X.mass p i) + log (Y.mass p i)) := by
  have hx := (mass_pos p hp X i).ne'
  have hy := (mass_pos p hp Y i).ne'
  have hz := (mass_pos p hp (X ⊔ Y) i).ne'
  have ht := (mass_pos p hp T i).ne'
  rw [ratio, joint_eq p (same_refl X i) (same_refl Y i),
    Real.log_div (mul_ne_zero hz ht) (mul_ne_zero hx hy), Real.log_mul hz ht, Real.log_mul hx hy]

theorem entropy_defect {X Y T : Observation Ω} (hx : T ≤ X) (hy : T ≤ Y) :
    entropy p X + entropy p Y - entropy p (X ⊔ Y) - entropy p T =
    ∑ a, ∑ b, reference p T a b * klFun (ratio p X Y T a b) := by
  have he := reweight_sum p hp hx hy (fun a b => log (ratio p X Y T a b)) (by
    intro a b i ha hb
    dsimp only [ratio]
    rw [joint_eq p ha hb, joint_eq p (same_refl X i) (same_refl Y i),
      mass_eq p ha, mass_eq p hb, mass_eq p (coarsen hx ha)])
  have ht := reweight_sum p hp hx hy (fun _ _ => 1) (by intros; rfl)
  simp only [mul_one] at ht
  simp only [klFun_apply, mul_sub, mul_add, mul_one, ← mul_assoc, sum_sub_distrib, sum_add_distrib]
  rw [ht, he, reference_sum p hp]
  simp only [entropy, log_ratio p hp, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  ring

theorem entropy_defect_nonneg {X Y T : Observation Ω} (hx : T ≤ X) (hy : T ≤ Y) :
    0 ≤ entropy p X + entropy p Y - entropy p (X ⊔ Y) - entropy p T := by
  rw [entropy_defect p hp hx hy]
  exact sum_nonneg fun a _ => sum_nonneg fun b _ =>
    mul_nonneg (reference_nonneg p hp T a b) (klFun_nonneg (ratio_nonneg p hp X Y T a b))

theorem entropy_defect_zero {X Y T : Observation Ω} (hx : T ≤ X) (hy : T ≤ Y) :
    entropy p X + entropy p Y - entropy p (X ⊔ Y) - entropy p T = 0 ↔
      IndependentGiven p X Y T := by
  rw [entropy_defect p hp hx hy]
  have hn (a b : Ω) : 0 ≤ reference p T a b * klFun (ratio p X Y T a b) :=
    mul_nonneg (reference_nonneg p hp T a b) (klFun_nonneg (ratio_nonneg p hp X Y T a b))
  have he (a b : Ω) : klFun (ratio p X Y T a b) = 0 ↔
      joint p X Y a b * T.mass p a = X.mass p a * Y.mass p b := by
    rw [klFun_eq_zero_iff (ratio_nonneg p hp X Y T a b), ratio,
      div_eq_iff (mul_pos (mass_pos p hp X a) (mass_pos p hp Y b)).ne', one_mul]
  constructor
  · intro hz a b ht
    have hrow := (sum_eq_zero_iff_of_nonneg
      (fun a _ => sum_nonneg (fun b _ => hn a b))).mp hz a (mem_univ _)
    have hab := (sum_eq_zero_iff_of_nonneg (fun b _ => hn a b)).mp hrow b (mem_univ _)
    exact (he a b).mp ((mul_eq_zero.mp hab).resolve_left (reference_pos p hp ht).ne')
  · intro hi
    apply sum_eq_zero
    intro a _
    apply sum_eq_zero
    intro b _
    by_cases hab : T.same a b
    · rw [(he a b).mpr (hi a b hab), mul_zero]
    · simp [reference, within, hab]

/-- Shannon entropy of partitions with the coarser-first order. -/
def shannon (hn : ∑ i, p i = 1) : Rank (Observation Ω) where
  val := entropy p
  zero := entropy_bot p hn
  strict := entropy_strict p hp
  submod := by
    intro X Y
    linarith [entropy_defect_nonneg p hp (inf_le_left : X ⊓ Y ≤ X) inf_le_right]

theorem modular_iff_independent (hn : ∑ i, p i = 1) (X Y : Observation Ω) :
    (shannon p hp hn).ModularPair X Y ↔ IndependentGiven p X Y (X ⊓ Y) := by
  change entropy p X + entropy p Y - entropy p (X ⊔ Y) = entropy p (X ⊓ Y) ↔ _
  rw [← sub_eq_zero]
  exact entropy_defect_zero p hp inf_le_left inf_le_right

end Filtrations.Observation
