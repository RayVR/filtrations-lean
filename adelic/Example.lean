import FixedLines

/-!
# Two rational sequences with identical eventual contacts

The limits use the ordinary filter at infinity. The last result
passes to a field of germs to compare relative derivations.
-/

noncomputable section

open NumberField IsDedekindDomain ValuedModule RankModule Matrix PlaceModule MetricLattice
  Filter Topology Asymptotics Hyperrat RealFiltration
open scoped NNReal

namespace ArithmeticLine

def slow (n : ℕ) : ℚ := nearOne (n.factorial : ℚ) 0

def fast (n : ℕ) : ℚ := nearOne (n.factorial : ℚ) ((2 ^ (n^2) : ℕ) : ℚ)

/-- The column is primitive since (b+1)D - bN = 1. -/
private theorem reduced_pair (b m : ℕ) :
    let z := nearOne (b : ℚ) (m : ℚ)
    let k := b * (1 + b*m)
    z.num = ((1 + (b+1)*k : ℕ) : ℤ) ∧ z.den = 1 + b*k := by
  let k := b * (1 + b*m)
  let N := 1 + (b+1)*k
  let D := 1 + b*k
  have pos : 0 < (D : ℤ) := by unfold D; positivity
  have primitive : IsCoprime (N : ℤ) (D : ℤ) := by
    refine ⟨-(b : ℤ), (b : ℤ)+1, ?_⟩
    unfold N D
    push_cast
    ring
  have cop := Int.isCoprime_iff_nat_coprime.mp primitive
  let z := ((N : ℤ) : ℚ) / ((D : ℤ) : ℚ)
  have num : z.num = (N : ℤ) := Rat.num_div_eq_of_coprime pos cop
  have den : z.den = D := Int.ofNat_injective (Rat.den_div_eq_of_coprime pos cop)
  have eq : nearOne (b : ℚ) (m : ℚ) = z := by
    unfold z N D k nearOne
    push_cast
    field_simp
    ring
  dsimp only
  rw [eq]
  exact ⟨num,den⟩

/-- The determinant against the fixed line at one. -/
private theorem det_one (b m : ℕ) :
    let z := nearOne (b : ℚ) (m : ℚ)
    z.num - (z.den : ℤ) = ((b * (1 + b*m) : ℕ) : ℤ) := by
  dsimp only
  rw [(reduced_pair b m).1,(reduced_pair b m).2]
  push_cast
  ring

private theorem discard_unit (p a w : ℤ) (r : ℕ) :
    p^r ∣ a * (1 + p*w) ↔ p^r ∣ a := by
  have cop : IsCoprime p (1+p*w) := ⟨-w,1,by ring⟩
  exact ⟨fun h => cop.pow_left.dvd_of_dvd_mul_right h, fun h => dvd_mul_of_dvd_left h _⟩

private theorem det_formula (b m : ℕ) (c d : ℤ) :
    let z := nearOne (b : ℚ) (m : ℚ)
    z.num*d - (z.den : ℤ)*c =
      (d-c) + (b : ℤ)*(1 + b*(m : ℤ)) * (b*(d-c)+d) := by
  dsimp only
  rw [(reduced_pair b m).1,(reduced_pair b m).2]
  push_cast
  ring

/-- A sufficient cutoff for agreement at all depths. The base
may even be composite. No adelic model or filter is needed. -/
theorem pair_cutoff {p n : ℕ} (hp : 0 < p) (c d : ℤ)
    (high : p * max 1 (d-c).natAbs ≤ n) (r : ℕ) :
    (p : ℤ)^r ∣ (fast n).num*d - ((fast n).den : ℤ)*c ↔
    (p : ℤ)^r ∣ (slow n).num*d - ((slow n).den : ℤ)*c := by
  let b := n.factorial
  let m := (2 : ℕ)^(n^2)
  let delta (j : ℕ) := (d-c) + (b : ℤ)*(1+b*(j : ℤ)) * (b*(d-c)+d)
  have a : (fast n).num*d - ((fast n).den : ℤ)*c = delta m := det_formula b m c d
  have z : (slow n).num*d - ((slow n).den : ℤ)*c = delta 0 := by
    simpa [slow,delta,b] using det_formula b 0 c d
  rw [a,z]
  by_cases h : d-c = 0
  · have dvd : (p : ℤ) ∣ (b : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp (by simpa [h] using high))
    obtain ⟨w,hw⟩ := dvd
    have eq (j : ℕ) : delta j = (b : ℤ) * d * (1 + (p : ℤ)*(w*j)) := by
      unfold delta
      rw [h,hw]
      ring
    rw [eq,eq,discard_unit,discard_unit]
  have pos : 1 ≤ (d-c).natAbs := Int.natAbs_pos.mpr h
  rw [max_eq_right pos] at high
  have dvd : (p : ℤ)*(d-c) ∣ (b : ℤ) := by
    rw [Int.dvd_natCast,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.dvd_factorial (Nat.mul_pos hp pos) high
  obtain ⟨w,hw⟩ := dvd
  have eq (j : ℕ) : delta j =
      (d-c) * (1 + (p : ℤ)*(w*(1+b*(j : ℤ))*(b*(d-c)+d))) := by
    unfold delta
    rw [hw]
    ring
  rw [eq,eq,discard_unit,discard_unit]

/-- At each index, some prime greater than the index separates
the two sequences at depth one against the same line. -/
theorem separating_prime (n : ℕ) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧
      (p : ℤ) ∣ (fast n).num - ((fast n).den : ℤ) ∧
      ¬ (p : ℤ) ∣ (slow n).num - ((slow n).den : ℤ) := by
  let b := n.factorial
  let m := (2 : ℕ) ^ (n^2)
  have h : 0 < b*m := Nat.mul_pos (Nat.factorial_pos n) (by unfold m; positivity)
  obtain ⟨p,hp,div⟩ := Nat.exists_prime_and_dvd (show 1 + b*m ≠ 1 by omega)
  have ne : ¬ p ∣ b := fun e =>
    hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_left e m)).mp div)
  have gt : n < p := lt_of_not_ge fun le => ne (Nat.dvd_factorial hp.pos le)
  refine ⟨p,hp,gt,?_,?_⟩
  · unfold fast
    rw [det_one,Int.natCast_dvd_natCast]
    exact dvd_mul_of_dvd_right div b
  have e : (slow n).num - ((slow n).den : ℤ) = (b : ℤ) := by
    simpa [slow,b] using det_one b 0
  rw [e,Int.natCast_dvd_natCast]
  exact ne

/-- The height is the logarithm of the numerator. -/
theorem nearOne_height (b m : ℕ) :
    absLogHeight₁ (nearOne (b : ℚ) (m : ℚ)) =
      Real.log (1 + ((b : ℝ) + 1) * (b * (1 + b * (m : ℝ)))) := by
  let k := b * (1 + b*m)
  let N := 1 + (b+1)*k
  let D := 1 + b*k
  have le : (D : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (show D ≤ N by unfold N D; gcongr; omega)
  have num := (reduced_pair b m).1
  have den := (reduced_pair b m).2
  rw [← Rat.cast_id (nearOne (b : ℚ) (m : ℚ)), absLogHeight₁_ratCast, num, den,
    Int.natAbs_natCast, max_eq_left le]
  simp [N,k]

private theorem error_bound (b m : ℕ) (hb : 0 < b) :
    let H := absLogHeight₁ (nearOne (b : ℚ) (m : ℚ))
    let r := Real.log (max 1 (m : ℝ))
    0 ≤ H-r ∧ H-r ≤ Real.log 5 + 3 * Real.log (b : ℝ) := by
  let B : ℝ := b
  let M := max 1 (m : ℝ)
  have b1 : 1 ≤ B := by unfold B; exact_mod_cast (show 1 ≤ b from hb)
  have m1 : 1 ≤ M := le_max_left _ _
  have mp : 0 < M := zero_lt_one.trans_le m1
  have bp : 0 < B := zero_lt_one.trans_le b1
  have mb : M ≤ B*M := le_mul_of_one_le_left mp.le b1
  have m3 : M ≤ B^3*M :=
    le_mul_of_one_le_left mp.le (one_le_pow₀ b1)
  have small : M ≤ 1 + (B+1)*(B*(1+B*(m : ℝ))) := by
    apply max_le
    · exact le_add_of_nonneg_right (by positivity)
    have h : (m : ℝ) ≤ B * m := le_mul_of_one_le_left (by positivity) b1
    calc
      _ ≤ 1 + B * (m : ℝ) := h.trans (le_add_of_nonneg_left zero_le_one)
      _ ≤ B * (1 + B * (m : ℝ)) := le_mul_of_one_le_left (by positivity) b1
      _ ≤ (B+1) * (B * (1 + B * (m : ℝ))) :=
          le_mul_of_one_le_left (by positivity) (by linarith)
      _ ≤ _ := le_add_of_nonneg_left zero_le_one
  have large : 1 + (B+1)*(B*(1+B*(m : ℝ))) ≤ 5 * B^3 * M := by
    calc
      _ ≤ B^3*M + (B+B)*(B*(B*M+B*M)) := by
        have mm : (m : ℝ) ≤ M := le_max_right _ _
        have BM := m1.trans mb
        have B3M := m1.trans m3
        gcongr
      _ = _ := by ring
  dsimp only
  rw [nearOne_height]
  refine ⟨sub_nonneg.mpr (Real.log_le_log mp small), sub_le_iff_le_add.mpr ?_⟩
  have le := Real.log_le_log (mp.trans_le small) large
  rw [Real.log_mul (by positivity) mp.ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow] at le
  norm_num at le
  exact le

private theorem factorial_high : Tendsto Nat.factorial atTop atTop :=
  tendsto_atTop_mono Nat.self_le_factorial tendsto_id

private theorem scale_high : Tendsto (fun n : ℕ => (n : ℝ)^2) atTop atTop :=
  (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop

private theorem small_error :
    (fun n : ℕ => Real.log 5 + 3 * Real.log (n.factorial : ℝ)) =o[atTop]
      (fun n => (n : ℝ)^2) := by
  have const : (fun _ : ℕ => Real.log 5) =o[atTop] (fun n : ℕ => (n : ℝ)^2) := by
    apply isLittleO_const_left.mpr
    right
    refine scale_high.congr' (Eventually.of_forall fun n => ?_)
    exact (Real.norm_of_nonneg (sq_nonneg (n : ℝ))).symm
  have times : (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) =o[atTop]
      (fun n => (n : ℝ)^2) := by
    simpa [Function.comp_def, pow_two] using
      (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop).mul_isLittleO
        (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop)
  refine const.add ((IsBigO.trans_isLittleO ?_ times).const_mul_left 3)
  apply IsBigO.of_bound 1
  apply Eventually.of_forall
  intro n
  have pos : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have low : 1 ≤ (n.factorial : ℝ) := by exact_mod_cast (show 1 ≤ n.factorial from Nat.factorial_pos n)
  have up : (n.factorial : ℝ) ≤ (n : ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  have le := Real.log_le_log pos up
  rw [Real.log_pow] at le
  simp only [one_mul,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg low)]
  exact le.trans (le_abs_self _)

private theorem height_error (m : ℕ → ℕ) :
    Tendsto (fun n : ℕ => (absLogHeight₁ (nearOne (n.factorial : ℚ) (m n : ℚ)) -
        Real.log (max 1 (m n : ℝ))) / (n : ℝ)^2) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ small_error.tendsto_div_nhds_zero
  · exact Eventually.of_forall (fun n =>
      div_nonneg (error_bound _ (m n) (Nat.factorial_pos n)).1 (sq_nonneg _))
  exact Eventually.of_forall (fun n =>
    div_le_div_of_nonneg_right (error_bound _ (m n) (Nat.factorial_pos n)).2 (sq_nonneg _))

/-- Both sequences converge to one in the real topology. -/
theorem pair_real :
    Tendsto (fun n => (slow n : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n => (fast n : ℝ)) atTop (𝓝 1) := by
  have bound (m : ℕ → ℕ) :
      Tendsto (fun n : ℕ => ((nearOne (n.factorial : ℚ) (m n : ℚ) : ℚ) : ℝ))
        atTop (𝓝 1) := by
    have high : Tendsto (fun n : ℕ => (n.factorial : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp factorial_high
    have h := tendsto_inv_atTop_zero.comp high
    have r (n : ℕ) := real_error _ (m n) (Nat.factorial_pos n)
    have t : Tendsto (fun n : ℕ => ((nearOne (n.factorial : ℚ) (m n : ℚ) : ℚ) : ℝ) - 1)
        atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall (fun n => (r n).1.le))
        (Eventually.of_forall (fun n => by simpa using (r n).2.le)) h
    simpa using t.add_const 1
  exact ⟨by simpa [slow] using bound (fun _ => 0), bound (fun n => 2 ^ (n^2))⟩

/-- The height difference survives division by the square of the index. -/
theorem pair_heights :
    Tendsto (fun n : ℕ => absLogHeight₁ (slow n) / (n : ℝ)^2) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => absLogHeight₁ (fast n) / (n : ℝ)^2) atTop (𝓝 (Real.log 2)) := by
  refine ⟨by simpa [slow] using height_error (fun _ => 0), ?_⟩
  have t := (height_error (fun n => 2 ^ (n^2))).add_const (Real.log 2)
  rw [zero_add] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n pos
  have lo : 1 ≤ (((2 ^ (n^2)) : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ (2 : ℕ)^(n^2) from one_le_pow₀ (by decide))
  unfold fast
  rw [max_eq_right lo]
  push_cast
  rw [Real.log_pow]
  push_cast
  field_simp
  ring

variable {K : Type} [Field K] [NumberField K] (A : AdelicModel K)

/-- The cutoff may depend on the prime and the test column.
It is independent of the depth. -/
theorem pair_contacts (v : HeightOneSpectrum (𝓞 K))
    {c : Matrix (Fin 2) Unit (𝓞 K)} {f : Matrix Unit (Fin 2) (𝓞 K)} (left : f * c = 1) :
    ∀ᶠ n in atTop, ∀ r : ℕ,
      (A.lattices v).pairing.pair (indicator (graph A (fast n : K)))
        ((r : ℝ≥0) • indicator (line A c)) =
      (A.lattices v).pairing.pair (indicator (graph A (slow n : K)))
        ((r : ℝ≥0) • indicator (line A c)) := by
  have div (d : ℕ) (pos : 0 < d) : ∀ᶠ n : ℕ in atTop, d ∣ n.factorial := by
    filter_upwards [eventually_ge_atTop d] with n le
    exact Nat.dvd_factorial pos le
  filter_upwards [fixed_line A v left factorial_high div] with n eq
  exact eq (2^(n^2))

private theorem size_nearOne (b m : ℕ) :
    size A (graph A ((nearOne (b : ℚ) (m : ℚ) : ℚ) : K)) (graph A 1) =
      (b : ℝ) * (1 + (b : ℝ) * (m : ℝ)) := by
  rw [size_one]
  have e := congrArg (Int.cast (R := ℝ)) (det_one b m)
  push_cast at e
  rw [e,abs_of_nonneg (by positivity)]

/-- The exponential of the excess contact at one. The sum over
primes precedes the limit in the index. -/
theorem pair_ratio (n : ℕ) :
    size A (graph A (fast n : K)) (graph A 1) / size A (graph A (slow n : K)) (graph A 1) =
      1 + (n.factorial : ℝ) * 2^(n^2) := by
  have pos : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have small : size A (graph A (slow n : K)) (graph A 1) = (n.factorial : ℝ) := by
    simpa [slow] using size_nearOne A n.factorial 0
  rw [small,fast,size_nearOne]
  push_cast
  field_simp

/-- The aggregate at a single test line detects the entire
normalized height difference in this example. -/
theorem pair_total :
    Tendsto (fun n : ℕ => Real.log
      (size A (graph A (fast n : K)) (graph A 1) /
       size A (graph A (slow n : K)) (graph A 1)) / (n : ℝ)^2)
        atTop (𝓝 (Real.log 2)) := by
  simp only [pair_ratio]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds pair_heights.2 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n pos
    have b1 : 1 ≤ (n.factorial : ℝ) := by
      exact_mod_cast (show 1 ≤ n.factorial from Nat.factorial_pos n)
    have le : (2 : ℝ)^(n^2) ≤ 1 + n.factorial * (2 : ℝ)^(n^2) :=
      (le_mul_of_one_le_left (by positivity) b1).trans (le_add_of_nonneg_left zero_le_one)
    have lower := Real.log_le_log (by positivity) le
    rw [Real.log_pow] at lower
    push_cast at lower
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact lower
  apply Eventually.of_forall
  intro n
  rw [fast,nearOne_height]
  push_cast
  have b1 : 1 ≤ (n.factorial : ℝ) := by
    exact_mod_cast (show 1 ≤ n.factorial from Nat.factorial_pos n)
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply Real.log_le_log (by positivity)
  apply le_add_of_nonneg_of_le zero_le_one
  exact (le_mul_of_one_le_left (by positivity) b1).trans
    (le_mul_of_one_le_left (by positivity) (by linarith))

variable {U : Ultrafilter ℕ}

def squareScale (cofinal : (U : Filter ℕ) ≤ atTop) : U.Scale :=
  ⟨fun n => (n : ℝ)^2,scale_high.mono_left cofinal⟩

/-- A relative derivation distinguishes the two germs. Every
relative derivation kills the germ of the slow sequence. -/
theorem pair_derivation (cofinal : (U : Filter ℕ) ≤ atTop) :
    let L := squareScale cofinal
    ∃ t u : Hyperrat L, ↑slow = t.1 ∧ ↑fast = u.1 ∧ t ∈ smallHeightField L ∧
      ∃ D : Derivation (smallHeightField L) (Hyperrat L) (Hyperrat L), D t = 0 ∧ D u = 1 := by
  let L := squareScale cofinal
  have nz (x : ℕ → ℚ) : ∀ᶠ n in U, L.1 n = 0 → absLogHeight₁ (x n) = 0 := by
    filter_upwards [L.eventually_pos] with n pos
    exact fun h => False.elim (pos.ne' h)
  have small : (fun n => absLogHeight₁ (slow n)) =o[U] L.1 :=
    (isLittleO_iff_tendsto' (nz slow)).mpr (pair_heights.1.mono_left cofinal)
  have large : Tendsto (fun n => absLogHeight₁ (fast n) / L.1 n) U (𝓝 (Real.log 2)) :=
    pair_heights.2.mono_left cofinal
  have bd : (fun n => absLogHeight₁ (fast n)) =O[U] L.1 :=
    isBigO_of_div_tendsto_nhds (nz fast) _ large
  let t : Hyperrat L := ⟨slow,slow,small.isBigO,rfl⟩
  let u : Hyperrat L := ⟨fast,fast,bd,rfl⟩
  have ts : t ∈ smallHeightField L :=
    (mem_smallHeightField_iff_isLittleO (a := t) (x := slow) rfl).mpr small
  have tr : Transcendental (smallHeightField L) u := by
    intro alg
    have low := (mem_smallHeightField_iff_isLittleO (a := u) (x := fast) rfl).mp
      (mem_smallHeightField_of_isAlgebraic alg)
    exact (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne
      (tendsto_nhds_unique low.tendsto_div_nhds_zero large)
  obtain ⟨D,h⟩ := Derivation.exists_apply_eq_of_algebraicIndependent
    (t := fun _ : Unit => u) (algebraicIndependent_unique_type_iff.mpr tr) (fun _ => (1 : Hyperrat L))
  exact ⟨t,u,rfl,rfl,ts,D,D.map_algebraMap ⟨t,ts⟩,h ()⟩

end ArithmeticLine
