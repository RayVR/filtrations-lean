import NormalMixture

/-!
# An array for each site

Average over the choice of one column in each row of
each array. The choices are independent. Their entries
can have arbitrary dependence.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real Finset
open scoped ENNReal NNReal

namespace HeightGeometry.Mixture
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ι I J : Type} [Fintype ι] [Fintype I] [Fintype J]

theorem transversals [DecidableEq I] [DecidableEq ι] (x : ι → I → J → ℝ) :
    (∏ l, product (x l)) = (∑ c : ι → I → J, phase (∑ l, ∑ i, x l i (c l i))) /
      ((Fintype.card J:ℂ)^Fintype.card I)^Fintype.card ι := by
  simp_rw [transversal]
  rw [prod_div_distrib,prod_const,card_univ,Fintype.prod_sum
    (fun l (f : I → J) => phase (∑ i, x l i (f i)))]
  simp only [phase,Complex.ofReal_sum,sum_mul,Complex.exp_sum]

theorem array_average [Nonempty J] (X : Ω → ι → I → J → ℝ) {Y : Ω → ℝ}
    (h : ∀ c : ι → I → J, IdentDistrib (fun ω => ∑ l, ∑ i, X ω l i (c l i)) Y P P) :
    Integrable (fun ω => ∏ l, product (X ω l)) P ∧
    (∫ ω, ∏ l, product (X ω l) ∂P) = ∫ ω, phase (Y ω) ∂P := by
  classical
  let C := ι → I → J
  let Z (c : C) (ω) := phase (∑ l, ∑ i, X ω l i (c l i))
  have eq (c : C) : IdentDistrib (Z c) (fun ω => phase (Y ω)) P P :=
    (h c).comp phase_measurable
  have int (c : C) : Integrable (Z c) P :=
    (eq c).integrable_iff.mpr (phase_integrable (h c).aemeasurable_snd)
  have ne : (Fintype.card J:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [transversals]
  refine ⟨(integrable_finsetSum univ (fun c _ => int c)).div_const _,?_⟩
  change (∫ ω, (∑ c, Z c ω) / _ ∂P) = _
  rw [integral_div,integral_finsetSum _ (fun c _ => int c)]
  simp_rw [(eq _).integral_eq]
  unfold C
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fun,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_pow,mul_div_cancel_left₀ _ (pow_ne_zero _ (pow_ne_zero _ ne))]

end HeightGeometry.Mixture
