import New.Lift.FullNorm.Main
import New.Zeta.LocalGain
import New.Zeta.FixedPrime.PairingPeriodic
import New.WittVanishing.DigitHeight.DivisorPairing
import New.Model.Adelic.Main

/-!
# A closed set of heights and its local changes

The closed set of attainable upper bounds on height determines every
Lipschitz envelope. A change of local lattices shears this set exactly.
The sum law and the two-output lattice law both act on it.
-/

noncomputable section
open Discrete NumberField IsDedekindDomain CatZeroCone FiltrationCone ModP
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {x y : X} {a b : ℝ} {G : ℝ≥0} {T : X → ℝ}

/-- The upper bounds at a single point form a closed ray or the empty set. -/
theorem height_iff_closure :
    HeightLE x a ↔ (x,a) ∈ closure (heightWitnesses X) := by
  constructor
  · intro h
    exact mem_closure_heightWitnesses fun Λ => by simpa using h Λ
  intro h Λ
  have closed : IsClosed {p : X × ℝ | lipschitzHeight Λ p.1 ≤ p.2} :=
    isClosed_le (continuous_lipschitzHeight.comp continuous_fst) continuous_snd
  have inc : heightWitnesses X ⊆ {p : X × ℝ | lipschitzHeight Λ p.1 ≤ p.2} := by
    rintro ⟨z,c⟩ hz
    simpa only [Set.mem_ofPred, Pi.zero_apply, sub_zero] using
      (lipschitzHeight_le_of_mem (Λ := Λ) (T := 0) hz)
  simpa only [Set.mem_ofPred, mul_zero, add_zero] using closure_minimal inc closed h

/-- Taking all slopes removes the change of Lipschitz constants.
The same closed set describes the heights after every local move. -/
theorem shear (hT : IsLocalSum G T) :
    (∀ Λ : ℝ≥0, lipschitzHeight (Λ + G) x T ≤ a) ↔
      (x, a + T x) ∈ closure (heightWitnesses X) := by
  rw [← height_iff_closure]
  constructor
  · intro h Λ
    simpa only [mul_zero, add_zero] using sub_le_iff_le_add.mp
      (hT.sub_le_lipschitzHeight.trans (h Λ))
  intro h Λ
  exact hT.lipschitzHeight_le_sub.trans (by simpa using h (Λ + 2 * G))

/-- The sum of the inputs pays the height of the output and its local gain. -/
theorem sum (hT : IsLocalSum G T) (hx : HeightLE x a) (hy : HeightLE y b) :
    HeightLE (x ∔ y) (a + b - (T x + T y - T (x ∔ y))) := by
  intro Λ
  have h := hT.lipschitzHeight_coneAdd_sub_le (x := x) (y := y) (Λ := Λ)
  have hx' := hx (Λ + 2 * G)
  have hy' := hy (Λ + 2 * G)
  linarith

/-- The two output heights have one common budget. In particular the same
split works for every pair of slopes on the outputs. -/
theorem exchange (hT : IsLocalSum G T) (hx : HeightLE x a) (hy : HeightLE y b) :
    ∃ c d : ℝ, HeightLE (x ⊓ y) c ∧ HeightLE (x ⊔ y) d ∧
      c + d + submodularGap T x y ≤ a + b := by
  let f (Λ : ℝ≥0) := lipschitzHeight Λ (x ⊓ y)
  let g (Λ : ℝ≥0) := lipschitzHeight Λ (x ⊔ y)
  have law (u v : ℝ≥0) : f u + g v + submodularGap T x y ≤ a + b := by
    refine (lipschitzHeight_inf_add_sup_le u v G T (hT := hT)).trans ?_
    apply add_le_add
    · simpa using hx (u + v + 3 * G)
    · simpa using hy (u + v + 3 * G)
  have bf : BddAbove (Set.range f) :=
    ⟨a + b - submodularGap T x y - g 0, Set.forall_mem_range.mpr fun u => by linarith [law u 0]⟩
  refine ⟨⨆ u, f u, a + b - submodularGap T x y - ⨆ u, f u, ?_, ?_, by linarith⟩
  · intro u
    simpa using le_ciSup bf u
  intro v
  have h : (⨆ u, f u) ≤ a + b - submodularGap T x y - g v :=
    ciSup_le fun u => by linarith [law u v]
  change g v ≤ _
  linarith

theorem at_zero (hx : HeightLE x 0) (Λ : ℝ≥0) : lipschitzHeight Λ x = 0 :=
  le_antisymm (by simpa using hx Λ) lipschitzHeight_nonneg

/-- The locus of height zero is closed. -/
theorem closed_zero (X : FiltrationCone F) : IsClosed {z : X | HeightLE z 0} := by
  simp only [height_iff_closure]
  exact isClosed_closure.preimage (continuous_id.prodMk continuous_const)

/-- The ordinary information points lie in a closed set stable under the
natural operations used to compare observations. -/
theorem stable_zero (hx : HeightLE x 0) (hy : HeightLE y 0)
    (c : ℝ≥0) {α : Type} (Z : SampleSpace → α) :
    HeightLE (x ∔ y) 0 ∧ HeightLE (x ⊓ y) 0 ∧ HeightLE (x ⊔ y) 0 ∧
    HeightLE (c • x) 0 ∧ HeightLE (condProj Z x) 0 ∧ HeightLE (info X Z) 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, heightLE_info_zero Z⟩
  · simpa using hx.coneAdd hy
  · intro Λ
    simpa [at_zero hx, at_zero hy] using
      (lipschitzHeight_inf_le (x := x) (y := y) (Λ := Λ))
  · intro Λ
    simpa [at_zero hx, at_zero hy] using
      (lipschitzHeight_sup_le (x := x) (y := y) (Λ := Λ))
  · simpa using hx.smul c
  · exact hx.condProj Z

/-- A positive local gain certifies positive distance from any pair
of zero-height points, including ordinary observations. -/
theorem gain_distance (hT : IsLocalSum G T) {u v : X} (hu : HeightLE u 0)
    (hv : HeightLE v 0) :
    T x + T y - T (x ∔ y) ≤ 2 * (G : ℝ) * (dist x u + dist y v) := by
  have h := hT.lipschitzHeight_coneAdd_sub_le (x := x) (y := y) (Λ := 0)
  have left := lipschitzHeight_le_add_dist (Λ := 2 * G) (x := x) (y := u) (T := 0)
  have right := lipschitzHeight_le_add_dist (Λ := 2 * G) (x := y) (y := v) (T := 0)
  simp [at_zero hu, at_zero hv] at left right
  rw [zero_add] at h
  linarith [lipschitzHeight_nonneg (Λ := 0) (x := x ∔ y)]

open Finset

/-- Contact with a ray, in the units used in the product formula. -/
def contact (v : HeightOneSpectrum (𝓞 F)) (y x : X) (r : ℝ≥0) : ℝ :=
  v.normalizedLogNorm * (v.pairing.pair y (r • x) - ⟪y, r • x⟫)

theorem contact_nonneg (v : HeightOneSpectrum (𝓞 F)) (y x : X) (r : ℝ≥0) :
    0 ≤ contact v y x r :=
  mul_nonneg v.normalizedLogNorm_pos.le (sub_nonneg.mpr (v.pairing.inner_le_pairing ..))

/-- Two displacements on the same ray are a preserved pair. Hence the
local excess can only grow when the test goes farther along that ray. -/
theorem contact_mono (v : HeightOneSpectrum (𝓞 F)) (y x : X) :
    Monotone (contact v y x) := by
  intro r s hrs
  obtain ⟨d,rfl⟩ := exists_add_of_le hrs
  have keep : v.PreservesInner (r • x) (d • x) := by
    simp [HeightOneSpectrum.PreservesInner, v.red_smul, CatZeroCone.inner_smul_smul,
      CatZeroCone.inner_self, v.norm_red]
  have h := v.isLocalPairing_pairing y keep
  rw [smul_coneAdd_smul, CatZeroCone.inner_smul_right] at h
  apply mul_le_mul_of_nonneg_left _ v.normalizedLogNorm_pos.le
  rw [CatZeroCone.inner_smul_right, CatZeroCone.inner_smul_right, NNReal.coe_add]
  linarith

/-! ## Different real depths at different primes -/

private theorem pair_le_on_ray (B : BusemannPairing X 1) (z x : X) (r : ℝ≥0) :
    B.pair (z ∔ x) (r • x) ≤ B.pair x (r • x) +
      r * (⟪z,x⟫ + ‖z‖ ^ 2 / 2) := by
  rcases eq_or_ne r 0 with rfl | h
  · simp [BusemannPairing.zero_right]
  have hpos : (0 : ℝ) < r := NNReal.coe_pos.mpr (pos_of_ne_zero h)
  apply le_of_mul_le_mul_left _ hpos
  have p := B.pair_coneAdd_le (r • z) (r • x)
  rw [← smul_coneAdd, BusemannPairing.smul_left, BusemannPairing.smul_left,
    CatZeroCone.inner_smul_smul, CatZeroCone.norm_smul] at p
  linarith

/-- The total logarithmic weight of a finite real divisor. -/
def weight (s : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ≥0) : ℝ :=
  ∑ v ∈ s, v.normalizedLogNorm * r v

theorem weight_nonneg (s : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ≥0) :
    0 ≤ weight s r :=
  sum_nonneg fun v _ => mul_nonneg v.normalizedLogNorm_pos.le (r v).coe_nonneg

/-- The cost of all depths depends on their weighted sum. Only the
two-point gain bound for the given family of pairings is needed. -/
theorem contact_by_gain (B : HeightOneSpectrum (𝓞 F) → BusemannPairing X 1)
    (s : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ≥0)
    (ha : 0 ≤ a) (pay : ∀ t : ℝ≥0,
      let T (z : X) := ∑ v ∈ s, v.normalizedLogNorm * (B v).pair z (r v • x)
      0 ≤ t * b + a - T (t • y) - T x + T (t • y ∔ x)) :
    ∑ v ∈ s, v.normalizedLogNorm * (B v).excess y (r v • x) ≤
      b + ‖y‖ * Real.sqrt (2 * weight s r * a) := by
  let T (z : X) := ∑ v ∈ s, v.normalizedLogNorm * (B v).pair z (r v • x)
  have bound (z : X) : T (z ∔ x) ≤ T x + weight s r * (⟪z,x⟫ + ‖z‖ ^ 2 / 2) := by
    unfold T weight
    rw [sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    rw [mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (pair_le_on_ray (B v) z x (r v)) v.normalizedLogNorm_pos.le
  let E := T y - weight s r * ⟪y,x⟫ - b
  have hw := weight_nonneg s r
  have scaled (t : ℝ≥0) : t * E ≤ a + weight s r * (t * ‖y‖) ^ 2 / 2 := by
    have h : 0 ≤ t * b + a - T (t • y) - T x + T (t • y ∔ x) := pay t
    have hu := bound (t • y)
    have eq : T (t • y) = t * T y := by
      simp only [T,BusemannPairing.smul_left,Finset.mul_sum,mul_left_comm]
    rw [eq] at h
    rw [CatZeroCone.inner_smul_left, CatZeroCone.norm_smul] at hu
    unfold E
    linarith
  have sharp : E ≤ ‖y‖ * Real.sqrt (2 * weight s r * a) := by
    rw [mul_right_comm (2 : ℝ) (weight s r), Real.sqrt_mul (by positivity), mul_comm _ (Real.sqrt (weight s r)),
      ← mul_assoc]
    refine Real.le_mul_of_forall_two_mul_le_sq_add_sq
      (mul_nonneg (CatZeroCone.norm_nonneg y) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _) ?_
    intro t
    rw [mul_pow, mul_pow, Real.sq_sqrt hw, Real.sq_sqrt (by positivity : 0 ≤ 2 * a)]
    linarith [scaled t]
  have eq : ∑ v ∈ s, v.normalizedLogNorm * (B v).excess y (r v • x) =
      T y - weight s r * ⟪y,x⟫ := by
    simp only [BusemannPairing.excess, one_mul, T, weight, CatZeroCone.inner_smul_right,
      mul_sub, sum_sub_distrib, sum_mul, mul_assoc]
  rw [eq, ← sub_le_iff_le_add']
  exact sharp

/-- Finite contact at the factorial scale with arbitrary real depths. -/
theorem contact_budget (s : Finset (HeightOneSpectrum (𝓞 F)))
    (r : HeightOneSpectrum (𝓞 F) → ℝ≥0) (hy : HeightLE y b) (hx : HeightLE x a) :
    ∑ v ∈ s, contact v y x (r v) ≤ b + ‖y‖ * Real.sqrt (2 * weight s r * a) := by
  let T (z : X) := ∑ v ∈ s, v.normalizedLogNorm * v.pairing.pair z (r v • x)
  let G : ℝ≥0 := ⟨∑ v ∈ s, v.normalizedLogNorm * ‖r v • x‖,
    sum_nonneg fun v _ => mul_nonneg v.normalizedLogNorm_pos.le (CatZeroCone.norm_nonneg _)⟩
  have localT : IsLocalSum G T := ⟨s, fun v => r v • x, le_rfl, rfl⟩
  have ha : 0 ≤ a := by simpa using (lipschitzHeight_nonneg (x := x)).trans (hx 0)
  suffices pay : ∀ t : ℝ≥0, 0 ≤ t * b + a - T (t • y) - T x + T (t • y ∔ x) by
    simpa only [contact,BusemannPairing.excess,one_mul] using
      contact_by_gain (x := x) (y := y) (b := b) (fun v => v.pairing) s r ha pay
  intro t
  have ht : HeightLE (t • y) (t * b) := by simpa using hy.smul t
  linarith [(lipschitzHeight_nonneg.trans ((sum localT ht hx) 0))]

theorem independent_tests {V : Type} {f : V → ℝ≥0 → ℝ} {C : ℝ}
    (atZero : ∀ v, f v 0 = 0)
    (all : ∀ (s : Finset V) (r : V → ℝ≥0), ∑ v ∈ s, f v (r v) ≤ C) :
    (∀ v, BddAbove (Set.range (f v))) ∧
      Summable (fun v => ⨆ d, f v d) ∧ (∑' v, ⨆ d, f v d) ≤ C := by
  classical
  have bd (v : V) : BddAbove (Set.range (f v)) := by
    refine ⟨C, Set.forall_mem_range.mpr fun d => ?_⟩
    simpa using all {v} (fun _ => d)
  have pos : 0 ≤ (fun v => ⨆ d, f v d) :=
    fun v => (atZero v).symm.trans_le (le_ciSup (bd v) 0)
  have replace (s : Finset V) : ∀ c : ℝ,
      (∀ r : V → ℝ≥0, ∑ v ∈ s, f v (r v) ≤ c) → ∑ v ∈ s, (⨆ d, f v d) ≤ c := by
    induction s using Finset.induction_on with
    | empty =>
      intro c h
      simpa using h 0
    | @insert v s hv ih =>
      intro c h
      rw [sum_insert hv, ← le_sub_iff_add_le]
      refine ciSup_le fun d => ?_
      rw [le_sub_comm]
      refine ih _ fun r => ?_
      have hm := h (Function.update r v d)
      rw [sum_insert hv, Function.update_self] at hm
      rw [le_sub_iff_add_le']
      refine le_trans (le_of_eq (congrArg (f v d + ·) ?_)) hm
      refine sum_congr rfl fun u hu => ?_
      rw [Function.update_of_ne (show u ≠ v by rintro rfl; contradiction)]
  have bound (s : Finset V) := replace s C (all s)
  exact ⟨bd, summable_of_sum_le pos bound, Real.tsum_le_of_sum_le pos bound⟩

/-- Discount the depth at rate q. The factor at each place multiplies
both the contact and its cost. -/
def net (q : ℝ) (y x : X) (v : HeightOneSpectrum (𝓞 F)) (r : ℝ≥0) : ℝ :=
  contact v y x r - q * (v.normalizedLogNorm * r)

private theorem finite_net (hy : HeightLE y b) (hx : HeightLE x a) {q C : ℝ}
    (hq : 0 ≤ q) (hC : 0 ≤ C) (pay : ‖y‖ ^ 2 * a ≤ 2 * q * C)
    (s : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ≥0) :
    ∑ v ∈ s, net q y x v (r v) ≤ b + C := by
  have hw := weight_nonneg s r
  have ha : 0 ≤ a := by simpa using (lipschitzHeight_nonneg (x := x)).trans (hx 0)
  have young : ‖y‖ * Real.sqrt (2 * weight s r * a) ≤ C + q * weight s r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [mul_le_mul_of_nonneg_left pay hw, sq_nonneg (C - q * weight s r)]
  unfold net
  rw [sum_sub_distrib, ← mul_sum]
  change (∑ v ∈ s, contact v y x (r v)) - q * weight s r ≤ b + C
  linarith [contact_budget s r hy hx]

/-- Optimize the real depth independently at every place. The result
is summable, even when the suprema are not attained. The form with C
allows the endpoint q = 0 if the reference has height zero. -/
theorem all_places (hy : HeightLE y b) (hx : HeightLE x a) {q C : ℝ}
    (hq : 0 ≤ q) (hC : 0 ≤ C) (pay : ‖y‖ ^ 2 * a ≤ 2 * q * C) :
    (∀ v, BddAbove (Set.range (net q y x v))) ∧
    Summable (fun v => ⨆ d, net q y x v d) ∧
    (∑' v, ⨆ d, net q y x v d) ≤ b + C := by
  apply independent_tests (fun v => by simp [net, contact, BusemannPairing.zero_right])
  exact finite_net hy hx hq hC pay

/-- The endpoint is the total contact over all primes and all depths. -/
theorem contact_total (hy : HeightLE y b) (hx : HeightLE x 0) :
    (∀ v, BddAbove (Set.range (contact v y x))) ∧
    Summable (fun v => ⨆ d, contact v y x d) ∧
    (∑' v, ⨆ d, contact v y x d) ≤ b := by
  have he : net 0 y x = fun v => contact v y x := by
    funext v d
    simp [net]
  simpa only [he, add_zero] using all_places (q := 0) (C := 0) hy hx le_rfl le_rfl (by simp)

/-- Local pairings on the zero-height locus see exactly the global
inner product, even when the residue maps raise that product. -/
theorem no_contact (hy : HeightLE y 0) (hx : HeightLE x 0)
    (v : HeightOneSpectrum (𝓞 F)) : v.pairing.pair y x = ⟪y,x⟫ := by
  have h := contact_budget {v} (fun _ => 1) hy hx
  have hu : v.normalizedLogNorm * (v.pairing.pair y x - ⟪y,x⟫) ≤ 0 := by
    simpa [contact] using h
  exact le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_right hu v.normalizedLogNorm_pos))
    (v.pairing.inner_le_pairing ..)

/-- The divisor estimate in the vanishing proof uses a particular choice
of depths. If the second height vanishes, the degree of the divisor drops out. -/
theorem divisor_bound (hy : HeightLE y b) (hx : HeightLE x 0) (u : 𝓞 F) :
    (X.divisorPairing u).excess y x ≤ b := by
  let Λ := (2 * (normalizedLogAbsNorm (u : F) * ‖x‖)).toNNReal
  have h := excess_le_add_sqrt (A := X) (v := u) (y := y) (z := x) (Λ := Λ)
    (Real.le_coe_toNNReal _)
  simpa [at_zero hx] using h.trans (add_le_add (hy Λ) le_rfl)

/-! ## Reconstruction from one prime -/

open Filter Topology

/-- The normalized pairing recovers the global inner product whenever
the product of depth and logarithmic prime weight tends to infinity.
Both the depth and the place may vary. -/
theorem recover_along {ι : Type*} {l : Filter ι} (v : ι → HeightOneSpectrum (𝓞 F))
    (r : ι → ℝ≥0) (escape : Tendsto (fun i => (v i).normalizedLogNorm * r i) l atTop)
    (hy : HeightLE y b) (hx : HeightLE x a) :
    Tendsto (fun i => (v i).pairing.pair y (r i • x) / (r i : ℝ)) l (𝓝 ⟪y,x⟫) := by
  have eventually_pos : ∀ᶠ i in l, 0 < (r i : ℝ) := by
    filter_upwards [escape.eventually (eventually_gt_atTop 0)] with i hi
    exact pos_of_mul_pos_right hi (v i).normalizedLogNorm_pos.le
  apply tendsto_order.mpr
  constructor
  · intro c hc
    filter_upwards [eventually_pos] with i hr
    rw [lt_div_iff₀ hr, mul_comm]
    refine lt_of_lt_of_le ?_ ((v i).pairing.inner_le_pairing y (r i • x))
    rw [CatZeroCone.inner_smul_right]
    exact mul_lt_mul_of_pos_left hc hr
  intro c hc
  let q := (c - ⟪y,x⟫) / 2
  have hq : 0 < q := by unfold q; linarith
  have ha : 0 ≤ a := by simpa using (lipschitzHeight_nonneg (x := x)).trans (hx 0)
  let C := ‖y‖ ^ 2 * a / (2 * q)
  have hC : 0 ≤ C := by unfold C; positivity
  have pay : ‖y‖ ^ 2 * a ≤ 2 * q * C :=
    (mul_div_cancel₀ _ (by positivity : 2 * q ≠ 0)).symm.le
  filter_upwards [eventually_pos, escape.eventually (eventually_gt_atTop ((b + C) / q))]
    with i hr hi
  have lt : b + C < (v i).normalizedLogNorm * r i * q := (div_lt_iff₀ hq).mp hi
  have bound : net q y x (v i) (r i) ≤ b + C := by
    simpa using finite_net hy hx hq.le hC pay {v i} (fun _ => r i)
  unfold net contact at bound
  rw [CatZeroCone.inner_smul_right] at bound
  rw [div_lt_iff₀ hr]
  apply lt_of_mul_lt_mul_left _ (v i).normalizedLogNorm_pos.le
  unfold q at lt bound
  linarith

/-- At one prime it suffices to increase the depth. -/
theorem recover_inner (v : HeightOneSpectrum (𝓞 F)) (hy : HeightLE y b) (hx : HeightLE x a) :
    Tendsto (fun r : ℝ≥0 => v.pairing.pair y (r • x) / (r : ℝ)) atTop (𝓝 ⟪y,x⟫) :=
  recover_along (fun _ => v) id
    ((tendsto_const_mul_atTop_of_pos v.normalizedLogNorm_pos).mpr
      (NNReal.tendsto_coe_atTop.mpr tendsto_id)) hy hx

/-- At depth one, the same result holds outside finite sets of primes. -/
theorem recover_at_primes (hy : HeightLE y b) (hx : HeightLE x a) :
    Tendsto (fun v : HeightOneSpectrum (𝓞 F) => v.pairing.pair y x) cofinite (𝓝 ⟪y,x⟫) := by
  have h := recover_along (F := F) id (fun _ => (1 : ℝ≥0)) (l := cofinite)
    (by simpa using (HeightOneSpectrum.tendsto_normalizedLogNorm (F := F))) hy hx
  simpa using h

/-- Two finite-height points with identical local actions at unbounded
depths agree. Tests by just the two points suffice. -/
theorem recover_point (v : HeightOneSpectrum (𝓞 F)) (hy : HeightLE y b) (hx : HeightLE x a)
    (eq : ∃ᶠ r : ℝ≥0 in atTop, ∀ u ∈ ({x,y} : Set X),
      v.pairing.pair u (r • y) = v.pairing.pair u (r • x)) : y = x := by
  have same (u : X) {c : ℝ} (hu : HeightLE u c) (mem : u ∈ ({x,y} : Set X)) :
      ⟪u,y⟫ = ⟪u,x⟫ := by
    apply tendsto_nhds_unique_of_frequently_eq (recover_inner v hu hy) (recover_inner v hu hx)
    exact eq.mono fun r h => congrArg (· / (r : ℝ)) (h u mem)
  exact CatZeroCone.eq_of_inner_self_le (same y hy (by simp)).le (same x hx (by simp)).symm.le

/-- The ray of a point has no excess against itself. -/
theorem self_ray (v : HeightOneSpectrum (𝓞 F)) (x : X) (r : ℝ≥0) :
    v.pairing.pair x (r • x) = r * ‖x‖ ^ 2 := by
  apply le_antisymm
  · simpa only [v.red_smul, CatZeroCone.inner_smul_right, CatZeroCone.inner_self, v.norm_red]
      using v.pairing_le_inner_red x (r • x)
  simpa only [CatZeroCone.inner_smul_right, CatZeroCone.inner_self] using
    v.pairing.inner_le_pairing x (r • x)

/-! ## Cost of a coincidence -/

/-- Two points with the same local action have the same norm. -/
theorem same_norm {v : HeightOneSpectrum (𝓞 F)}
    (same : v.pairing.SamePairing x y) : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by
  have hx := v.pairing.pair_le_mul_sq_add_sq x y
  have hy := v.pairing.pair_le_mul_sq_add_sq y x
  rw [← same x, BusemannPairing.pair_self] at hx
  rw [same y, BusemannPairing.pair_self] at hy
  linarith

private theorem scaled_young (v : HeightOneSpectrum (𝓞 F)) (x y : X) (r : ℝ≥0) :
    v.pairing.pair y (r • x) ≤ r * (‖y‖ ^ 2 / 4 + ‖x‖ ^ 2) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [BusemannPairing.zero_right]
  have h := v.pairing.pair_le_mul_sq_add_sq ((r / 2) • y) (r • x)
  rw [BusemannPairing.smul_left, CatZeroCone.norm_smul, CatZeroCone.norm_smul,
    NNReal.coe_div, NNReal.coe_ofNat] at h
  apply le_of_mul_le_mul_left _ (NNReal.coe_pos.mpr (pos_of_ne_zero hr))
  linarith

/-- A quantitative comparison. Local excess pays for the loss of
distance, with the same height budget at every prime in the sum. -/
theorem contact_error (s : Finset (HeightOneSpectrum (𝓞 F)))
    (r : HeightOneSpectrum (𝓞 F) → ℝ≥0) (hx : HeightLE x a) (hy : HeightLE y b) :
    (∑ v ∈ s, contact v y x (r v)) ≤ a + b + weight s r * dist x y ^ 2 / 4 := by
  let T (z : X) := ∑ v ∈ s, v.normalizedLogNorm * v.pairing.pair z (r v • x)
  let G : ℝ≥0 := ⟨∑ v ∈ s, v.normalizedLogNorm * ‖r v • x‖,
    sum_nonneg fun v _ => mul_nonneg v.normalizedLogNorm_pos.le (CatZeroCone.norm_nonneg _)⟩
  have localT : IsLocalSum G T := ⟨s, fun v => r v • x, le_rfl, rfl⟩
  have main : T x + T y - T (x ∔ y) ≤ a + b := by
    have h := (sum localT hx hy) 0
    linarith [lipschitzHeight_nonneg (x := x ∔ y) (Λ := 0)]
  refine le_trans ?_ (add_le_add main le_rfl)
  unfold T weight
  rw [← sum_add_distrib, ← sum_sub_distrib, sum_mul, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  unfold contact
  rw [self_ray, CatZeroCone.inner_smul_right, CatZeroCone.inner_comm y x, dist_sq_eq]
  have h := mul_le_mul_of_nonneg_left (scaled_young v x (x ∔ y) (r v)) v.normalizedLogNorm_pos.le
  rw [norm_coneAdd_sq] at h
  linarith

/-- A simultaneous coincidence of the two local moves at positive
depth costs at least one quarter of the squared distance per unit
of weighted depth. -/
theorem coincidence_cost (s : Finset (HeightOneSpectrum (𝓞 F)))
    (r : HeightOneSpectrum (𝓞 F) → ℝ≥0) (hx : HeightLE x a) (hy : HeightLE y b)
    (same : ∀ v ∈ s, v.pairing.SamePairing (r v • y) (r v • x)) :
    weight s r * dist x y ^ 2 ≤ 4 * (a + b) := by
  have lower : (∑ v ∈ s, contact v y x (r v)) = weight s r * dist x y ^ 2 / 2 := by
    rw [weight, sum_mul, sum_div]
    refine sum_congr rfl fun v hv => ?_
    by_cases hr : r v = 0
    · simp [hr, contact, BusemannPairing.zero_right]
    have hn := same_norm (same v hv)
    rw [CatZeroCone.norm_smul, CatZeroCone.norm_smul, mul_pow, mul_pow] at hn
    have hne : (r v : ℝ) ≠ 0 := by exact_mod_cast hr
    have eq := mul_left_cancel₀ (pow_ne_zero 2 hne) hn
    rw [contact, ← same v hv y, self_ray, CatZeroCone.inner_smul_right,
      CatZeroCone.inner_comm y x, dist_sq_eq, eq]
    ring
  linarith [contact_error s r hx hy]

/-! ## Two digit periods at one place -/

open Function LatticeBox DigitProfile
open IsDedekindDomain.HeightOneSpectrum

private theorem period_small (p : ℕ) {t : ℝ} {d : ℝ≥0} (ht : (d : ℝ) ≤ t) :
    d • (fun _ : Unit => window 1 t (p * t)) ≤ stairs p 1 t := by
  intro i
  refine DigitProfile.le_def.mpr fun j μ => ?_
  change d * window 1 t (p * t) j μ ≤ _
  rw [window_apply, stairs_apply]
  by_cases h : j < 1 ∧ μ ∈ Set.Ioc t (p * t)
  · rw [ite_eq_left h, ite_eq_left h.2, show j = 0 by omega]
    have hm : (d : ℝ) ≤ μ := ht.trans h.2.1.le
    simpa using Real.toNNReal_mono hm
  rw [ite_eq_right h, mul_zero]
  exact zero_le

/-- Up to the starting scale of a period, its local action agrees
with the action of the residue on every test point. -/
theorem period_pair (X : FiltrationCone F) (v : HeightOneSpectrum (𝓞 F))
    {V : SampleSpace → Unit → ℤ} (hV : UniformMod (v.p ^ 1) V)
    {t : ℝ} (pos : 0 < t) {d : ℝ≥0} (ht : (d : ℝ) ≤ t) :
    let C := SplittingHoms.intCoordinates F Unit
    v.pairing.SamePairing (d • X.digitPoint (fun _ => window 1 t (v.p * t)) (C ∘ V))
      (d • info X (coordMod C.basis (v.p ^ 1) ∘ V)) := by
  let C := SplittingHoms.intCoordinates F Unit
  have h := (isFrobenius_intCoordinates (κ := Unit) v).samePairing_boxRep
    (X := X) pos (period_small v.p ht) hV
  have eq := (isPeriodSum_period v.prime_p pos 1).digitPoint_eq_info
    (C := C) (X := X) (hV.uniform (ω := C.basis))
  rw [digitPoint_smul, digitPoint_smul, eq] at h
  exact h

private theorem split_window {p t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    window 1 t (p * t) + window 1 (p * t) (p * (p * t)) = window 1 t (p ^ 2 * t) := by
  have left : t ≤ p * t := by nlinarith
  have right : p * t ≤ p * (p * t) := by nlinarith
  ext i μ : 2
  simp only [window_apply, add_apply, sq, mul_assoc, Set.mem_Ioc]
  split_ifs <;> grind

/-- The residue x and the two-digit point U stay fixed as the
window moves. This order of quantifiers permits a diagonal limit. -/
theorem centered_periods (X : FiltrationCone F) (v : HeightOneSpectrum (𝓞 F)) :
    ∃ (E : SampleSpace → Unit → ZMod (v.p ^ 2)) (R : SampleSpace → Unit → ZMod (v.p ^ 1))
      (x U : X), Uniform E ∧ Uniform R ∧ x = info X R ∧ DependsOnVar x E ∧
      HeightLE x 0 ∧ HeightLE U 0 ∧ ‖x‖ ^ 2 = Real.log v.p ∧
      ‖U‖ ^ 2 = 2 * Real.log v.p ∧ ⟪x,U⟫ ≤ Real.log v.p ∧
      ∀ n : ℕ, ∃ y z : X, IsCentered y ∧ IsCentered z ∧ DependsOnVar y E ∧ DependsOnVar z E ∧
        y ∔ z = U ∧ ‖y‖ = ‖x‖ ∧ ‖z‖ = ‖x‖ ∧
        (∀ j : ℕ, j ≤ n → v.pairing.pair y ((j : ℝ≥0) • x) = j * ‖x‖ ^ 2) ∧
        (∀ j : ℕ, j ≤ n → v.pairing.pair z ((j : ℝ≥0) • x) = j * ‖x‖ ^ 2) := by
  let p := v.p
  have hp : p.Prime := v.prime_p
  have hp' : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  let C := SplittingHoms.intCoordinates F Unit
  obtain ⟨E,hE,hf⟩ := (DependsOnFinite.const ()).exists_uniform_independent (Unit → ZMod (p ^ 2))
  let V := boxRep C.basis ∘ E
  have hV : UniformMod (p ^ 2) V := uniformMod_boxRep C.basis hE hf
  have hV' := hV.pow_mono (by decide : 1 ≤ 2)
  let R := coordMod C.basis (p ^ 1) ∘ V
  have hR : Uniform R := hV'.uniform
  let x := info X R
  have hx : ‖x‖ ^ 2 = Real.log p := by
    simpa [Nat.card_fun] using (hR.norm_info_sq (X := X))
  have htot : ‖info X E‖ ^ 2 = 2 * Real.log p := by
    simpa [Nat.card_fun, Real.log_pow] using (hE.norm_info_sq (X := X))
  have hm : ⟪x,info X E⟫ ≤ ⟪x,x⟫ := hE.inner_info_le dependsOnVar_info hR.dependsOnFinite
  rw [CatZeroCone.inner_self, hx] at hm
  have reads : DependsOnVar x E :=
    dependsOnVar_info.mono ((Function.FactorsThrough.rfl.comp_left (boxRep C.basis)).comp_left
      (coordMod C.basis (p ^ 1)))
  refine ⟨E,R,x,info X E,hE,hR,rfl,reads,heightLE_info_zero R,heightLE_info_zero E,hx,htot,hm,?_⟩
  intro n
  let D := (n : ℝ≥0) + 1
  have hD : 1 ≤ D := le_add_self
  let t := (D : ℝ)
  have ht : 0 < t := NNReal.coe_pos.mpr (zero_lt_one.trans_le hD)
  have ht' : t ≤ (p : ℝ) * t := by nlinarith
  let a := fun _ : Unit => window 1 t ((p : ℝ) * t)
  let b := fun _ : Unit => window 1 (p * t) (p * (p * t))
  let c := window 1 t ((p : ℝ) ^ 2 * t)
  have ha : IsPeriodSum p 1 (a ()) := isPeriodSum_period hp ht _
  have hb : IsPeriodSum p 1 (b ()) := isPeriodSum_period hp (ht.trans_le ht') _
  have hc : IsPeriodSum p 2 c := isPeriodSum_window hp ht 1 2
  have he : a + b = fun _ => c := funext fun _ => split_window hp1 ht
  let y := X.digitPoint a (C ∘ V)
  let z := X.digitPoint b (C ∘ V)
  have hy : ‖y‖ ^ 2 = Real.log p := by
    rw [show ‖y‖ ^ 2 = _ from (ha.hasFullNorm_hom (X := X) (C := C) hV').norm_sq_eq,
      profileInner_eq_profileMass fun _ => ha.eq_one]
    simp [profileMass, ha.logMass_eq]
  have hz : ‖z‖ ^ 2 = Real.log p := by
    rw [show ‖z‖ ^ 2 = _ from (hb.hasFullNorm_hom (X := X) (C := C) hV').norm_sq_eq,
      profileInner_eq_profileMass fun _ => hb.eq_one]
    simp [profileMass, hb.logMass_eq]
  have eq : y ∔ z = info X E := by
    have insideA : ∀ k, (a k).IsSupportedIn c :=
      fun k => hc.eq_one.of_le ((show a k ≤ (a + b) k by simp).trans_eq (congrFun he k))
    have insideB : ∀ k, (b k).IsSupportedIn c :=
      fun k => hc.eq_one.of_le ((show b k ≤ (a + b) k by simp).trans_eq (congrFun he k))
    unfold y z
    rw [← hc.digitPoint_add insideA insideB hV, he]
    exact hc.digitPoint_eq_info hE
  have py (r : ℝ≥0) (hr : r ≤ D) : v.pairing.SamePairing (r • y) (r • x) :=
    period_pair X v hV' ht (NNReal.coe_le_coe.mpr hr)
  have pz (r : ℝ≥0) (hr : r ≤ D) : v.pairing.SamePairing (r • z) (r • x) :=
    period_pair X v hV' (ht.trans_le ht') ((NNReal.coe_le_coe.mpr hr).trans ht')
  have obs (w : X) (hw : ‖w‖ ^ 2 = Real.log p)
      (ph : ∀ r : ℝ≥0, r ≤ D → v.pairing.SamePairing (r • w) (r • x))
      (j : ℕ) (hj : j ≤ n) : v.pairing.pair w ((j : ℝ≥0) • x) = j * ‖x‖ ^ 2 := by
    have hj' : (j : ℝ≥0) ≤ D := (Nat.cast_le.mpr hj).trans (le_self_add)
    rw [← ph _ hj' w, self_ray, hw, hx, NNReal.coe_natCast]
  have readsV : V.FactorsThrough E := Function.FactorsThrough.rfl.comp_left (boxRep C.basis)
  have readsY : DependsOnVar y E := dependsOnVar_digitPoint_comp.mono readsV
  have readsZ : DependsOnVar z E := dependsOnVar_digitPoint_comp.mono readsV
  exact ⟨y,z,by unfold y; infer_instance,by unfold z; infer_instance,readsY,readsZ,
    eq,(sq_eq_sq₀ (norm_nonneg y) (norm_nonneg x)).mp (hy.trans hx.symm),
    (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg x)).mp (hz.trans hx.symm), obs y hy py, obs z hz pz⟩

/-! ## Passage from bounded to arbitrary depth -/

/-- Equality at one depth implies equality at every smaller depth. -/
theorem shallower {v : HeightOneSpectrum (𝓞 F)} (hn : ‖y‖ = ‖x‖) {s r : ℝ≥0}
    (h : v.pairing.pair y (s • x) = s * ‖x‖ ^ 2) (hr : r ≤ s) :
    v.pairing.SamePairing (r • y) (r • x) := by
  have hb := (v.pairing.pair_sub_pair_le_mul_dist_right y (s • x) (r • x)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (dist_pair_smul s r x)
      zero_le_one) (norm_nonneg y))
  rw [hn, one_mul, ← CatZeroCone.norm_def, NNReal.dist_eq, abs_of_nonneg
    (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr)), h] at hb
  apply v.pairing.samePairing_of_norm_sq_add_le
  rw [CatZeroCone.norm_smul, CatZeroCone.norm_smul, hn, BusemannPairing.smul_left]
  linarith [mul_le_mul_of_nonneg_left hb r.coe_nonneg]

open CatZeroCone.Ultralimit

/-- Choose a divergent depth slowly enough to retain a property
that holds almost everywhere at each fixed depth. -/
theorem choose_depth (P : ℕ → ℕ → Prop)
    (h : ∀ n, ∀ᶠ k in hyperfilter ℕ, P n k) :
    ∃ d : ℕ → ℕ, Tendsto d (hyperfilter ℕ) atTop ∧ ∀ᶠ k in hyperfilter ℕ, P (d k) k := by
  classical
  refine ⟨fun k => Nat.findGreatest (fun n => P n k) k, tendsto_atTop.2 fun n => ?_, ?_⟩
  · filter_upwards [h n, Nat.hyperfilter_le_atTop (eventually_ge_atTop n)] with k pk hk
    exact Nat.le_findGreatest hk pk
  filter_upwards [h 0] with k hk
  exact Nat.findGreatest_spec (P := fun n => P n k) (Nat.zero_le k) hk

private theorem approx_limit {d : ℕ → ℕ} (hd : Tendsto d (hyperfilter ℕ) atTop)
    {g : ℕ → ℝ} {c : ℝ}
    (h : ∀ᶠ k in hyperfilter ℕ, dist (g k) c < 1 / ((d k : ℝ) + 1)) :
    Tendsto g (hyperfilter ℕ) (𝓝 c) := by
  have lim : Tendsto (fun k => 1 / ((d k : ℝ) + 1)) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hd
  refine Metric.tendsto_nhds.mpr fun ε pos => ?_
  filter_upwards [h, lim.eventually_lt_const pos] with k hk lt
  exact hk.trans lt

/-- A test before passage to the ultrapower. Only one test vector x is needed. -/
private def sample (v : HeightOneSpectrum (𝓞 F)) (x : X)
    (j k : ℕ) (w : X.M.Filtration) : ℝ :=
  (X.lattices v).pairing.pair w ((k.factorial : ℝ≥0) • (j : ℝ≥0) • x.out k) /
    ((k.factorial : ℝ≥0) : ℝ)

private theorem sample_limit (v : HeightOneSpectrum (𝓞 F)) (x : X) (j : ℕ)
    {w : ℕ → X.M.Filtration} {y : X} (hy : Represents w y) :
    Tendsto (fun k => sample v x j k (w k)) (hyperfilter ℕ)
      (𝓝 (v.pairing.pair y ((j : ℝ≥0) • x))) :=
  (X.lattices v).pairing.tendsto_atScales NNReal.factorial_pos hy
    (x.represents_out.smul (j : ℝ≥0))

private theorem sample_all (v : HeightOneSpectrum (𝓞 F)) (x : X)
    {d : ℕ → ℕ} (hd : Tendsto d (hyperfilter ℕ) atTop)
    {w : ℕ → X.M.Filtration}
    (h : ∀ᶠ k in hyperfilter ℕ, dist ‖w k‖ ‖x‖ < 1 / ((d k : ℝ) + 1) ∧
      ∀ j : ℕ, j ≤ d k →
        dist (sample v x j k (w k)) (j * ‖x‖ ^ 2) < 1 / ((d k : ℝ) + 1)) :
    ∃ y : X, Represents w y ∧ ‖y‖ = ‖x‖ ∧
      ∀ r : ℝ≥0, v.pairing.SamePairing (r • y) (r • x) := by
  have hn := approx_limit hd (g := fun k => ‖w k‖) (c := ‖x‖) (h.mono fun _ hk => hk.1)
  let y : X := ofFamily (hyperfilter ℕ) w
  have hy : Represents w y := ⟨hn.isBoundedUnder_le, rfl⟩
  have eq := tendsto_nhds_unique hy.tendsto_norm hn
  refine ⟨y,hy,eq,fun r => ?_⟩
  obtain ⟨j,hj⟩ := exists_nat_ge r
  apply shallower eq _ hj
  rw [NNReal.coe_natCast]
  refine tendsto_nhds_unique (sample_limit v x j hy) (approx_limit hd ?_)
  filter_upwards [h,hd.eventually (eventually_ge_atTop j)] with k hk ge
  exact hk.2 j ge

/-- At each fixed place there are two orthogonal points with one
and the same local action at every real depth. Their sum has height
zero, as does their common local representative. -/
theorem two_periods (X : FiltrationCone F) (v : HeightOneSpectrum (𝓞 F)) :
    ∃ x y z : X, HeightLE x 0 ∧ HeightLE (y ∔ z) 0 ∧
      ‖x‖ ^ 2 = Real.log v.p ∧ ‖y‖ ^ 2 = Real.log v.p ∧ ‖z‖ ^ 2 = Real.log v.p ∧
      ⟪y,z⟫ = 0 ∧ ⟪x,y ∔ z⟫ ≤ Real.log v.p ∧
      (∀ r : ℝ≥0, v.pairing.SamePairing (r • y) (r • x)) ∧
      (∀ r : ℝ≥0, v.pairing.SamePairing (r • z) (r • x)) := by
  obtain ⟨_,_,x,U,_,_,_,_,hx,hU,nx,nU,hu,h⟩ := centered_periods X v
  choose y z _cy _cz _readY _readZ hs hy hz ly lz using h
  let ε (n : ℕ) := (1 : ℝ) / (n + 1 : ℝ)
  let test (w : ℕ → X) (n k : ℕ) := dist ‖(w n).out k‖ ‖x‖ < ε n ∧
    ∀ j : ℕ, j ≤ n →
      dist (sample v x j k ((w n).out k)) (j * ‖x‖ ^ 2) < ε n
  have works (w : ℕ → X) (norms : ∀ n, ‖w n‖ = ‖x‖)
      (pairs : ∀ n j : ℕ, j ≤ n → v.pairing.pair (w n) ((j : ℝ≥0) • x) = j * ‖x‖ ^ 2)
      (n : ℕ) : ∀ᶠ k in hyperfilter ℕ, test w n k := by
    have hn := (w n).represents_out.tendsto_norm
    rw [norms n] at hn
    refine (Metric.tendsto_nhds.mp hn (ε n) Nat.one_div_pos_of_nat).and ?_
    refine (Set.finite_Iic n).eventually_all.mpr fun j hj => ?_
    have lim := sample_limit v x j (w n).represents_out
    rw [pairs n j hj] at lim
    exact Metric.tendsto_nhds.mp lim (ε n) Nat.one_div_pos_of_nat
  let close (n k : ℕ) :=
    dist (dist ((y n).out k ∔ (z n).out k) (U.out k)) 0 < ε n
  have together (n : ℕ) : ∀ᶠ k in hyperfilter ℕ, close n k := by
    have lim := ((y n).represents_out.coneAdd (z n).represents_out).tendsto_dist U.represents_out
    rw [hs, dist_self] at lim
    exact Metric.tendsto_nhds.mp lim (ε n) Nat.one_div_pos_of_nat
  obtain ⟨d,hd,ok⟩ := choose_depth (fun n k => test y n k ∧ test z n k ∧ close n k)
    (fun n => (works y hy ly n).and ((works z hz lz n).and (together n)))
  obtain ⟨Y,rY,nY,pY⟩ := sample_all v x (w := fun k => (y (d k)).out k) hd
    (ok.mono fun _ hk => hk.1)
  obtain ⟨Z,rZ,nZ,pZ⟩ := sample_all v x (w := fun k => (z (d k)).out k) hd
    (ok.mono fun _ hk => hk.2.1)
  have eq : Y ∔ Z = U := dist_eq_zero.mp <| tendsto_nhds_unique
    ((rY.coneAdd rZ).tendsto_dist U.represents_out) (approx_limit hd (ok.mono fun _ hk => hk.2.2))
  have mY : ‖Y‖ ^ 2 = Real.log v.p := by rw [nY,nx]
  have mZ : ‖Z‖ ^ 2 = Real.log v.p := by rw [nZ,nx]
  refine ⟨x,Y,Z,hx,by rwa [eq],nx,mY,mZ,?_,by rwa [eq],pY,pZ⟩
  rw [← eq, norm_coneAdd_sq, mY, mZ] at nU
  linarith

/-- Equality on every right ray forces equality in the other slot.
This only uses the four-point inequality and homogeneity on the left. -/
theorem ray_iff_row {Y : Type*} [CatZeroCone Y] (B : BusemannPairing Y 1) {y x : Y} :
    (∀ r : ℝ≥0, B.SamePairing (r • y) (r • x)) ↔ (∀ u, B.pair y u = B.pair x u) := by
  constructor
  · intro h u
    have one : B.SamePairing y x := by simpa using h 1
    have hn : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      have a := B.pair_le_mul_sq_add_sq x y
      have b := B.pair_le_mul_sq_add_sq y x
      rw [one x, B.pair_self] at a
      rw [← one y, B.pair_self] at b
      linarith
    have bound (y x : Y) (hn : ‖y‖ ^ 2 = ‖x‖ ^ 2)
        (he : ∀ r : ℝ≥0, B.SamePairing (r • y) (r • x)) :
        B.pair y u ≤ B.pair x u := by
      by_contra! lt
      obtain ⟨s,hs⟩ := exists_nat_gt ((‖u‖ ^ 2 / 2) / (B.pair y u - B.pair x u))
      have big := (div_lt_iff₀ (sub_pos.mpr lt)).mp hs
      let r := (s : ℝ≥0)
      have test := B.four_points (r • x) 0 (r • y) u
      rw [he r (r • x), B.pair_self, B.zero_left, B.zero_left, ← CatZeroCone.norm_def,
        B.smul_left, B.smul_left, CatZeroCone.norm_smul, CatZeroCone.norm_smul, mul_pow,
        mul_pow, hn, show (r : ℝ) = (s : ℝ) by simp [r]] at test
      linarith
    exact le_antisymm (bound y x hn h) (bound x y hn.symm fun r => (h r).symm)
  intro h r
  apply B.samePairing_of_norm_sq_le
  · rw [B.smul_left, h, ← B.smul_left, B.pair_self, one_mul]
    have a := B.pair_le_mul_sq_add_sq x y
    rw [← h, B.pair_self] at a
    rw [CatZeroCone.norm_smul, CatZeroCone.norm_smul, mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  rw [B.smul_left, ← h, ← B.smul_left, B.pair_self, one_mul]
  have a := B.pair_le_mul_sq_add_sq y x
  rw [h, B.pair_self] at a
  rw [CatZeroCone.norm_smul, CatZeroCone.norm_smul, mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

/-- Every finite-height test point is at least as close to the
finite-height representative as to another point in the same fibre. -/
theorem nearer {v : HeightOneSpectrum (𝓞 F)} (hx : HeightLE x a)
    (same : ∀ r : ℝ≥0, v.pairing.SamePairing (r • y) (r • x))
    {u : X} (hu : HeightLE u b) : dist u x ≤ dist u y := by
  have hn : ‖y‖ ^ 2 = ‖x‖ ^ 2 := same_norm (v := v) (by simpa using same 1)
  have h : ⟪u,y⟫ ≤ ⟪u,x⟫ := by
    apply ge_of_tendsto (recover_inner v hu hx)
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with r hr
    rw [le_div_iff₀ (NNReal.coe_pos.mpr hr), mul_comm, ← same r u, ← CatZeroCone.inner_smul_right]
    exact v.pairing.inner_le_pairing ..
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_eq, hn]
  linarith

/-- One fixed point agrees with a zero-height point at all depths,
yet is separated from every finite-height point by half its norm. -/
theorem separated (X : FiltrationCone F) (v : HeightOneSpectrum (𝓞 F)) :
    ∃ x y : X, HeightLE x 0 ∧
      (∀ r : ℝ≥0, v.pairing.SamePairing (r • y) (r • x)) ∧
      (∀ u, v.pairing.pair y u = v.pairing.pair x u) ∧
      ‖y‖ ^ 2 = Real.log v.p ∧ 0 < ‖y‖ ∧
      (∀ u : X, ∀ b : ℝ, HeightLE u b → ‖y‖ ≤ 2 * dist y u) := by
  obtain ⟨x,y,z,hx,_,nx,ny,nz,_,bound,ly,lz⟩ := two_periods X v
  have e : ∃ w : X, (∀ r : ℝ≥0, v.pairing.SamePairing (r • w) (r • x)) ∧
      ‖w‖ ^ 2 = Real.log v.p ∧ 2 * ⟪x,w⟫ ≤ Real.log v.p := by
    by_cases h : 2 * ⟪x,y⟫ ≤ Real.log v.p
    · exact ⟨y,ly,ny,h⟩
    exact ⟨z,lz,nz,by linarith [inner_add_inner_le x y z]⟩
  obtain ⟨w,lw,nw,small⟩ := e
  have pos : 0 < Real.log v.p := Real.log_pos (by exact_mod_cast v.prime_p.one_lt)
  have normpos : 0 < ‖w‖ := lt_of_le_of_ne (CatZeroCone.norm_nonneg w) (by
    intro h
    rw [← h] at nw
    linarith)
  refine ⟨x,w,hx,lw,(ray_iff_row v.pairing).mp lw,nw,normpos,?_⟩
  intro u b hu
  have near := nearer hx lw hu
  have far : ‖w‖ ≤ dist x w := by
    rw [← sq_le_sq₀ normpos.le dist_nonneg, dist_sq_eq, nx, nw]
    linarith
  rw [dist_comm w u]
  linarith [dist_triangle x u w, dist_comm x u]

/-- The mixed difference at depth r, divided by r, is the square
of a distance in the limit. Its definition uses only local pairings. -/
def mixed (v : HeightOneSpectrum (𝓞 F)) (x y : X) (r : ℝ≥0) : ℝ :=
  v.pairing.pair x (r • x) - v.pairing.pair y (r • x) -
    (v.pairing.pair x (r • y) - v.pairing.pair y (r • y))

theorem mixed_le (v : HeightOneSpectrum (𝓞 F)) (x y : X) (r : ℝ≥0) :
    mixed v x y r ≤ r * dist x y ^ 2 := by
  simpa only [mixed, CatZeroCone.dist_smul_smul, one_mul, sq, mul_left_comm] using
    v.pairing.sub_sub_le x y (r • x) (r • y)

/-- A single place suffices to reconstruct the global metric on
finite-height points. This formula uses no distance in the input. -/
theorem recover_distance (v : HeightOneSpectrum (𝓞 F)) (hx : HeightLE x a)
    (hy : HeightLE y b) :
    Tendsto (fun r : ℝ≥0 => mixed v x y r / r) atTop (𝓝 (dist x y ^ 2)) := by
  have h := ((recover_inner v hx hx).sub (recover_inner v hy hx)).sub
    ((recover_inner v hx hy).sub (recover_inner v hy hy))
  have he : ⟪x,x⟫ - ⟪y,x⟫ - (⟪x,y⟫ - ⟪y,y⟫) = dist x y ^ 2 := by
    rw [CatZeroCone.inner_self, CatZeroCone.inner_self, CatZeroCone.inner_comm y x, dist_sq_eq]
    ring
  simpa only [mixed, sub_div, he] using h

/-- Equivalently, the best common Lipschitz bound on the normalized
observations at one place is the original distance. -/
theorem metric_iff (v : HeightOneSpectrum (𝓞 F)) (hx : HeightLE x a)
    (hy : HeightLE y b) (C : ℝ≥0) :
    dist x y ≤ (C : ℝ) ↔ ∀ r : ℝ≥0, LipschitzWith (r * C)
      (fun u : X => v.pairing.pair u (r • x) - v.pairing.pair u (r • y)) := by
  constructor
  · intro h r
    refine LipschitzWith.of_le_add_mul (r * C) fun u u' => ?_
    have hp := v.pairing.sub_sub_le u u' (r • x) (r • y)
    rw [one_mul, CatZeroCone.dist_smul_smul] at hp
    rw [NNReal.coe_mul]
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h r.coe_nonneg)
      (dist_nonneg (x := u) (y := u'))]
  intro h
  have hh : dist x y ^ 2 ≤ C * dist x y := by
    apply le_of_tendsto (recover_distance v hx hy)
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with r hr
    rw [div_le_iff₀ (NNReal.coe_pos.mpr hr), mixed]
    have p := (h r).le_add_mul x y
    rw [NNReal.coe_mul] at p
    linarith
  rcases dist_nonneg (x := x) (y := y) |>.eq_or_lt with he | hp
  · exact he.ge.trans C.coe_nonneg
  rw [sq] at hh
  exact le_of_mul_le_mul_right hh hp

/-- Even the full local pairing in both slots at every real depth
does not determine the global sum. -/
theorem failure_of_descent (X : FiltrationCone F) (v : HeightOneSpectrum (𝓞 F)) :
    ∃ x y z : X, (∀ r : ℝ≥0,
      v.pairing.SamePairing (r • y) (r • x) ∧ v.pairing.SamePairing (r • z) (r • x)) ∧
      ¬ v.pairing.SamePairing (y ∔ z) (x ∔ x) := by
  obtain ⟨x,y,z,_,_,nx,ny,nz,orth,_,py,pz⟩ := two_periods X v
  refine ⟨x,y,z,fun r => ⟨py r, pz r⟩,fun he => ?_⟩
  have h := same_norm he
  rw [norm_coneAdd_sq, norm_coneAdd_sq, CatZeroCone.inner_self, nx, ny, nz, orth] at h
  linarith [Real.log_pos (by exact_mod_cast v.prime_p.one_lt : (1 : ℝ) < v.p)]

/-- Every number field admits a model with the reconstruction formula
and a point outside the closure of the finite-height locus at each prime. -/
theorem realized (F : Type) [Field F] [NumberField F] :
    ∃ X : FiltrationCone F, ∀ v : HeightOneSpectrum (𝓞 F),
      (∀ (x y : X) (a b : ℝ), HeightLE x a → HeightLE y b →
        Tendsto (fun r : ℝ≥0 => mixed v x y r / r) atTop (𝓝 (dist x y ^ 2))) ∧
      (∃ x y : X, HeightLE x 0 ∧ (∀ u, v.pairing.pair y u = v.pairing.pair x u) ∧
        0 < ‖y‖ ∧ ∀ u : X, ∀ b : ℝ, HeightLE u b → ‖y‖ ≤ 2 * dist y u) := by
  obtain ⟨A⟩ := AdelicModel.nonempty F
  let X : FiltrationCone F := ⟨A⟩
  refine ⟨X, fun v => ⟨fun _ _ _ _ hx hy => recover_distance v hx hy, ?_⟩⟩
  obtain ⟨x,y,hx,_,he,_,hp,sep⟩ := separated X v
  exact ⟨x,y,hx,he,hp,sep⟩

end HeightGeometry
