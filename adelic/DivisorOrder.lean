import DivisorCeiling

/-!
# The excess of two steps increases under divisibility

The intersection costs exactly its dimension times the
logarithm. The four-term order inequality compares the
remaining terms at each prime.
-/

noncomputable section
open NumberField IsDedekindDomain RankModule ValuedModule Matrix AdelicModel
  MetricLattice RealFiltration CatZeroCone FiltrationPairing
open scoped House NNReal RealInnerProductSpace

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : AdelicModel F}
  {D S : X.M.Sub Unit}
  (hd : IsDefinableFrom X.steps D)

theorem order_at_prime {m n : ℕ} (hn : 0 < n) (dvd : m ∣ n)
    (v : HeightOneSpectrum (𝓞 F)) :
    divisor (m : 𝓞 F) v ≤ divisor (n : 𝓞 F) v := by
  obtain ⟨b,rfl⟩ := dvd
  have nz : ((m*b : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Nat.cast_mul] at nz ⊢
  rw [divisor_mul nz,Finsupp.add_apply]
  exact le_add_of_nonneg_right (by positivity)

private theorem jump_mono {L : Type*} [CompleteMetricLattice L] (T : L)
    {a b : ℝ≥0} (le : a ≤ b) : a • indicator T ≤ b • indicator T := by
  have formula (r : ℝ≥0) (c : ℝ) :
      (r • indicator T).step c = if c ≤ 0 then ⊤ else if c ≤ r then T else ⊥ := by
    obtain rfl | pos := eq_zero_or_pos r
    · simp only [zero_smul,step_zero,NNReal.coe_zero]
      by_cases h : c ≤ 0 <;> simp [h]
    simp [step_smul pos.ne',step_indicator,div_le_iff₀ (NNReal.coe_pos.mpr pos)]
  intro c
  rw [formula,formula]
  have h : (a : ℝ) ≤ b := le
  split_ifs <;> first | exact le_rfl | exact bot_le | linarith

theorem divisor_nested (n : ℕ) (sub : S ≤ D) :
    (X.pairing n).pair (indicator S) (indicator D) = Real.log n * dim S := by
  apply le_antisymm
  · simpa using indicator_left_bound (X.pairing n) S D
  simpa [inner_indicator_indicator,inf_eq_left.mpr sub] using
    (X.pairing n).inner_le (indicator S) (indicator D)

theorem divisor_increases {m n : ℕ} (hn : 0 < n) (dvd : m ∣ n) (S D : X.M.Sub Unit) :
    (X.pairing m).pair (indicator S) (indicator D) - Real.log m * dim (S ⊓ D) ≤
      (X.pairing n).pair (indicator S) (indicator D) - Real.log n * dim (S ⊓ D) := by
  classical
  let s := (divisor (m : 𝓞 F)).support ∪ (divisor (n : 𝓞 F)).support
  have l : (divisor (m : 𝓞 F)).support ⊆ s := Finset.subset_union_left
  have r : (divisor (n : 𝓞 F)).support ⊆ s := Finset.subset_union_right
  have sub : indicator (S ⊓ D) ≤ indicator S := by
    intro c
    rw [step_indicator,step_indicator]
    split_ifs <;> first | exact le_rfl | exact inf_le_left
  rw [← divisor_nested (X := X) m (show S ⊓ D ≤ D from inf_le_right),
      ← divisor_nested (X := X) n (show S ⊓ D ≤ D from inf_le_right)]
  simp only [X.pair_eq_of_subset l,X.pair_eq_of_subset r,GlobalLattices.pair,Filtration.pow_unit,
    ← Finset.sum_sub_distrib,← mul_sub]
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ v.normalizedLogNorm_pos.le
  have le := (X.lattices v).pairing.monotone_sub (jump_mono D (order_at_prime hn dvd v)) sub
  linarith only [le]

end JetGeometry
