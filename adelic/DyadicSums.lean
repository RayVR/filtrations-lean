import NormalBlocks

/-!
# Dyadic sums without independence

Every set of 2^k distinct indices gives the same law after
normalization. The indices need no order. The condition does
not require exchangeability of the joint distributions.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real Finset
open scoped ENNReal NNReal

namespace HeightGeometry.Mixture

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
  {u v : ℝ}

variable {I J : Type} [Fintype I] [Fintype J]
local notation "N" => (Fintype.card J)
local notation "m" => (Fintype.card I)


/-- Every normalized dyadic sum has the specified marginal law. -/
def Dyadic (P : Measure Ω) (X : ℕ → Ω → ℝ) (Y : Ω → ℝ) : Prop :=
  ∀ s : Finset ℕ, ∀ k : ℕ, s.card = 2^k →
    IdentDistrib (fun ω => ∑ i ∈ s, X i ω) (fun ω => √s.card * Y ω) P P

omit [IsProbabilityMeasure P] in
theorem Dyadic.single (h : Dyadic P X Y) (i : ℕ) : IdentDistrib (X i) Y P P := by
  simpa using h {i} 0 (by simp)

omit [IsProbabilityMeasure P] in
theorem Dyadic.sum (h : Dyadic P X Y) (j : I → ℕ) (inj : Function.Injective j)
    {k : ℕ} (n : m = 2^k) :
    IdentDistrib (fun ω => ∑ i, X (j i) ω) (fun ω => √m * Y ω) P P := by
  simpa only [sum_image inj.injOn,card_image_of_injective _ inj,card_univ]
    using h (univ.image j) k (by rwa [card_image_of_injective _ inj,card_univ])

omit [IsProbabilityMeasure P] in
theorem Dyadic.weighted (h : Dyadic P X Y) (t : ℝ) :
    Dyadic P (fun i ω => t * X i ω) (fun ω => t * Y ω) := by
  intro s k n
  simpa only [mul_sum,mul_left_comm t] using (h s k n).const_mul t

omit [IsProbabilityMeasure P] in
theorem Dyadic.average (h : Dyadic P X Y) (j : I → ℕ) (inj : Function.Injective j)
    {k : ℕ} (n : m = 2^k) (t : ℝ) :
    IdentDistrib (fun ω => ∑ i, t * X (j i) ω / √m) (fun ω => t * Y ω) P P := by
  have ne : √m ≠ 0 := by rw [n]; positivity
  simpa only [one_div,← div_eq_inv_mul,← sum_div,← mul_sum,mul_div_cancel_left₀ _ ne]
    using ((h.weighted t).sum j inj n).const_mul (√m)⁻¹

theorem phase_measurable : Measurable phase := by
  apply Continuous.measurable
  unfold phase
  fun_prop

theorem phase_integrable (hy : AEMeasurable Y P) :
    Integrable (fun ω => phase (Y ω)) P :=
  (integrable_const 1).mono'
    (phase_measurable.comp_aemeasurable hy).aestronglyMeasurable
    (.of_forall fun _ => (phase_norm _).le)

/-- An array with distinct sites. -/
def array (e : I × J ↪ ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) (i : I) (j : J) : ℝ := X (e (i,j)) ω

theorem Dyadic.row_average [Nonempty J] (h : Dyadic P X Y) (e : I × J ↪ ℕ)
    (t : ℝ) {k : ℕ} (n : m = 2^k) :
    Integrable (fun ω => product (normalized (array e X ω) t)) P ∧
    (∫ ω, product (normalized (array e X ω) t) ∂P) = ∫ ω, phase (t * Y ω) ∂P := by
  classical
  let F (c : I → J) (ω : Ω) := phase (∑ i, normalized (array e X ω) t i (c i))
  have same (c : I → J) : IdentDistrib (F c) (fun ω => phase (t * Y ω)) P P :=
    (h.average (fun i => e (i,c i)) (fun _ _ eq => (Prod.mk.inj (e.injective eq)).1) n t).comp
      phase_measurable
  have int (c : I → J) : Integrable (F c) P :=
    (same c).integrable_iff.mpr (phase_integrable ((h.single 0).aemeasurable_snd.const_mul t))
  have ne : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [transversal]
  refine ⟨(integrable_finsetSum _ (fun c _ => int c)).div_const _,?_⟩
  change (∫ ω, (∑ c, F c ω) / (N:ℂ)^m ∂P) = _
  rw [integral_div,integral_finsetSum _ (fun c _ => int c)]
  simp_rw [(same _).integral_eq]
  rw [sum_const,card_univ,Fintype.card_fun,nsmul_eq_mul,Nat.cast_pow,
    mul_div_cancel_left₀ _ (pow_ne_zero _ ne)]

end HeightGeometry.Mixture
