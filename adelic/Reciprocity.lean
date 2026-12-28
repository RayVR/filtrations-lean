import Height
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# Local gains and divisor excesses

The first variation of the gain gives the excess. Conversely, divisors
supported at one prime recover every local gain once the cone metric
and the sum operation are known.
-/

noncomputable section

open NumberField IsDedekindDomain CatZeroCone CatZeroCone.Ultralimit FiltrationCone
  Filter Topology Finset
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {x y : X} {a b : ℝ}

section Variation

variable {Y : Type*} [CatZeroCone Y] {ν : ℝ} (B : BusemannPairing Y ν) (u w : Y)

/-- The gain on the two summands s u and w, with test direction w. -/
def gain (s : ℝ≥0) : ℝ :=
  B.pair (s • u) w + B.pair w w - B.pair (s • u ∔ w) w

/-- The first-order error has a sign and a quadratic bound. -/
theorem gain_error (s : ℝ≥0) :
    0 ≤ s * B.excess u w - gain B u w s ∧
    s * B.excess u w - gain B u w s ≤ ν * ((s : ℝ) * ‖u‖) ^ 2 / 2 := by
  have low := B.inner_le (s • u ∔ w) w
  rw [CatZeroCone.inner_comm, coneAdd_comm, inner_self_coneAdd,
    CatZeroCone.inner_comm w (s • u), CatZeroCone.inner_smul_left, coneAdd_comm] at low
  have high := B.pair_coneAdd_le (s • u) w
  rw [B.pair_self, CatZeroCone.inner_smul_left, CatZeroCone.norm_smul] at high
  rw [gain, B.smul_left, B.pair_self, BusemannPairing.excess]
  constructor <;> linarith

/-- Dividing the gain by the size of the perturbation recovers
the excess, including when the test point has positive height. -/
theorem gain_limit :
    Tendsto (fun s : ℝ≥0 => gain B u w s / (s : ℝ))
      (𝓝[>] 0) (𝓝 (B.excess u w)) := by
  have h : Tendsto (fun s : ℝ≥0 => (s : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    NNReal.tendsto_coe.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)
  have lo := tendsto_const_nhds (x := B.excess u w) |>.sub
    (h.mul_const (ν * ‖u‖ ^ 2 / 2))
  rw [zero_mul, sub_zero] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [le_div_iff₀ (NNReal.coe_pos.mpr hs)]
    linarith [(gain_error B u w s).2]
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [div_le_iff₀ (NNReal.coe_pos.mpr hs)]
  linarith [(gain_error B u w s).1]

end Variation

/-- A divisor gives the sum of local gains. Only the direction of
the test changes from one prime to another. -/
theorem excess_from_gains {d : 𝓞 F} {S : Finset (HeightOneSpectrum (𝓞 F))}
    (hd : (divisor d).support ⊆ S) (y x : X) :
    Tendsto (fun s : ℝ≥0 => (∑ v ∈ S, v.normalizedLogNorm *
      (v.pairing.pair (s • y) (divisor d v • x) + v.pairing.pair x (divisor d v • x) -
        v.pairing.pair (s • y ∔ x) (divisor d v • x))) / (s : ℝ))
      (𝓝[>] 0) (𝓝 ((X.divisorPairing d).excess y x)) := by
  simpa only [gain, divisorPairing_pair hd, mul_sub, mul_add, sum_sub_distrib,
    sum_add_distrib] using gain_limit (X.divisorPairing d) y x

open scoped nonZeroDivisors

/-- Some power of every finite prime is principal. The divisor of
its generator therefore isolates that prime. -/
theorem exists_supported (v : HeightOneSpectrum (𝓞 F)) :
    ∃ d : 𝓞 F, d ≠ 0 ∧ (divisor d).support = {v} := by
  classical
  have hv : v.asIdeal ∈ (Ideal (𝓞 F))⁰ := mem_nonZeroDivisors_of_ne_zero v.ne_bot
  have pp : Submodule.IsPrincipal (v.asIdeal ^ classNumber F) := by
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem hv (classNumber F)),
      ← SubmonoidClass.mk_pow v.asIdeal hv, map_pow]
    exact pow_card_eq_one
  let d := Submodule.IsPrincipal.generator (v.asIdeal ^ classNumber F)
  have e : Ideal.span {d} = v.asIdeal ^ classNumber F :=
    Submodule.IsPrincipal.span_singleton_generator _
  have hd : d ≠ 0 := fun z => (pow_ne_zero _ (show v.asIdeal ≠ 0 from v.ne_bot))
    (e.symm.trans (Ideal.span_singleton_eq_bot.mpr z))
  have mem : d ∈ v.asIdeal := (Ideal.span_singleton_le_iff_mem _).mp (e.trans_le
    (by simpa using Ideal.pow_le_pow_right (I := v.asIdeal) (classNumber_pos F)))
  have lv : (1 : ℤ) ≤ v.ord (d : F) := by
    simpa using (v.le_ord_iff_mem_pow (K := F) (e := 1) hd).mpr (by simpa using mem)
  have hpos : 0 < divisor d v := by
    rw [← NNReal.coe_pos, coe_divisor]
    exact_mod_cast (show (0 : ℤ) < v.ord (d : F) by omega)
  refine ⟨d,hd,Finset.ext fun w => ?_⟩
  rw [Finsupp.mem_support_iff,Finset.mem_singleton]
  refine ⟨fun h => ?_,by rintro rfl; exact hpos.ne'⟩
  obtain ⟨n,eq,m⟩ := exists_divisor_eq d w
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro hz; simp [hz] at eq; exact h eq)
  have sub : d ∈ w.asIdeal := by simpa using Ideal.pow_le_pow_right (I := w.asIdeal) hn m
  have power : v.asIdeal ^ classNumber F ≤ w.asIdeal :=
    e.symm.trans_le ((Ideal.span_singleton_le_iff_mem _).mpr sub)
  have hp : w.asIdeal.IsPrime := w.isPrime
  exact (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top
    (Ideal.IsPrime.le_of_pow_le power))).symm


/-- The single-prime divisor recovers the full local excess,
including tests at nonintegral depths. -/
theorem isolate {v : HeightOneSpectrum (𝓞 F)} {d : 𝓞 F}
    (hd : (divisor d).support = {v}) (y x : X) :
    (X.divisorPairing d).excess y ((divisor d v)⁻¹ • x) =
      v.normalizedLogNorm * v.pairing.excess y x := by
  have hv : divisor d v ≠ 0 := Finsupp.mem_support_iff.mp (by rw [hd]; exact mem_singleton_self _)
  have h (z : X) : (X.divisorPairing d).excess y z =
      ∑ w ∈ ({v} : Finset _), w.normalizedLogNorm * w.pairing.excess y (divisor d w • z) := by
    simp [BusemannPairing.excess, divisorPairing_pair hd.subset,
      normalizedLogAbsNorm_eq_sum_of_subset hd.subset,
      CatZeroCone.inner_smul_right, mul_sub, mul_assoc]
  rw [h, sum_singleton, smul_inv_smul₀ hv]

variable {ι : Type} [Fintype ι]

/-- The gain in the height bound for a sum is a difference of
divisor excesses with one correction from the cone metric. -/
theorem gain_from_excess {v : HeightOneSpectrum (𝓞 F)} {d : 𝓞 F}
    (hd : (divisor d).support = {v}) (z : ι → X) (o u : X) :
    let W := coneSum .univ z ∔ o
    let E := fun y : X => (X.divisorPairing d).excess y ((divisor d v)⁻¹ • u)
    v.normalizedLogNorm * ((∑ i, v.pairing.pair (z i) u) + v.pairing.pair o u -
      v.pairing.pair W u) =
    (∑ i, E (z i)) + E o - E W - v.normalizedLogNorm *
      (⟪W,u⟫ - (∑ i, ⟪z i,u⟫) - ⟪o,u⟫) := by
  dsimp only
  simp_rw [isolate hd, BusemannPairing.excess, one_mul, ← mul_sum, sum_sub_distrib]
  ring

/-- The correction has a fixed sign. It vanishes if all the
summands and the test split in a common flat. -/
theorem correction_nonneg (z : ι → X) (o u : X) :
    0 ≤ ⟪coneSum .univ z ∔ o,u⟫ - (∑ i, ⟪z i,u⟫) - ⟪o,u⟫ := by
  have h := inner_add_inner_le u (coneSum .univ z) o
  simp_rw [CatZeroCone.inner_comm _ u]
  linarith [sum_inner_le_inner_coneSum u (.univ : Finset ι) z]


/-- A version of the prime-sum height bound that uses only the
excesses of divisors and the cone geometry. The error in each
approximate height bound is unchanged. -/
theorem height_from_excess {z : ι → X} {D r : ι → ℝ}
    (hz : ∀ i, NearHeightLE (r i) (z i) (D i)) {o : X} (free : HeightLE o 0)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {R Λ : ℝ}
    (hΛ : (∑ v ∈ S, v.normalizedLogNorm) * R ≤ Λ)
    (u : HeightOneSpectrum (𝓞 F) → X) (hu : ∀ v ∈ S, ‖u v‖ ≤ R) :
    ∃ d : HeightOneSpectrum (𝓞 F) → 𝓞 F, (∀ v, d v ≠ 0 ∧ (divisor (d v)).support = {v}) ∧
      let W := coneSum .univ z ∔ o
      let E := fun v (y : X) =>
        (X.divisorPairing (d v)).excess y ((divisor (d v) v)⁻¹ • u v)
      NearHeightLE (∑ i, r i) W ((∑ i, (D i + 2 * (Λ * r i))) -
        ∑ v ∈ S, ((∑ i, E v (z i)) + E v o - E v W - v.normalizedLogNorm *
          (⟪W,u v⟫ - (∑ i, ⟪z i,u v⟫) - ⟪o,u v⟫))) := by
  choose d hd using exists_supported (F := F)
  refine ⟨d,hd,?_⟩
  dsimp only
  simp_rw [← fun v => gain_from_excess (hd v).2 z o (u v)]
  exact nearHeightLE_coneSum_sub_gain hz free hΛ
    (fun v hv => ⟨u v, hu v hv, by rw [sub_add_cancel]⟩)

end HeightGeometry
