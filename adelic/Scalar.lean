import LineDegree

/-!
# The local index of a scalar

A prime power kills the corresponding quotient by a ball. This
gives a lower bound on the index of a scalar. An upper bound follows
from the global height axiom applied to high powers, since indices
are superadditive under multiplication with addition of depths.
-/

noncomputable section

open NumberField IsDedekindDomain ValuedModule RankModule Matrix PlaceModule MetricLattice
  Filter Topology Discrete Finset
open scoped House

namespace ArithmeticLine

variable {K : Type} [Field K] [NumberField K] {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : AdelicModel K)

open PlaceModule.IntegralStructure

variable (v : HeightOneSpectrum (𝓞 K)) {a b : 𝓞 K}

local notation "R" => 𝓞 (AlgebraicClosure K)
local notation "L" => (A.lattices v)
local notation "o" => PlaceModule.ball (LocalLattices.place (A.lattices v)) 0 Unit
local notation "I₁" => (1 : Matrix Unit Unit (𝓞 K))
local notation "W" => (⊤ : A.M.Sub Unit)

theorem lattice_top (n : ℕ) :
    (L).lattice (⊤ : A.M.Sub ι) n = (L).place.ball 0 ι := by
  apply eq_of_le_of_val_le ((((L).isRay _).mem_Icc n).2)
  simp [val_lattice, val_ball]

theorem scalar_top (ha : a ≠ 0) :
    (W).map ((a • I₁).mapAlgebraMap K) = ⊤ := by
  have one : line A I₁ = W := by simp [line]
  simpa only [one] using projected A (a := I₁) (a • I₁) a ha (by simp)

/-- The log volume of the scalar image, relative to the unit ball. -/
theorem scalar_val (ha : a ≠ 0) (n : ℕ) :
    (L).truncatedIndex (a • I₁) W n =
      -val ((o).mapSup ((a • I₁).mapAlgebraMap R) ((L).place.ball n Unit)) := by
  rw [truncatedIndex, scalar_top A ha, lattice_top, val_ball]
  simp

theorem scalar_depth (ha : a ≠ 0) (n : ℕ) :
    (L).truncatedIndex (a • I₁) W n ≤ n := by
  rw [scalar_val A v ha]
  have h := val_mono (Sub.right_le_mapSup o ((a • I₁).mapAlgebraMap R)
    ((L).place.ball n Unit))
  simpa using neg_le_neg (by simpa [val_ball] using h :
    -(n : ℝ) ≤ val ((o).mapSup ((a • I₁).mapAlgebraMap R) ((L).place.ball n Unit)))

theorem scalar_lower (ha : a ≠ 0) (n : ℕ) (mem : a ∈ v.asIdeal ^ n) :
    (n : ℝ) ≤ (L).truncatedIndex (a • I₁) W n := by
  have kills : (algebraMap (𝓞 K) R a) • (1 : Matrix Unit Unit R) ∈
      (o).hom ((L).place.ball n Unit) := (L).pow_le_annihilator n mem
  have h : (a • I₁).mapAlgebraMap R ∈ (o).hom ((L).place.ball n Unit) := by
    convert kills using 1
    ext i j
    simp
  have le := val_mono (Sub.mapSup_le_iff.mpr ⟨h,le_rfl⟩)
  rw [scalar_val A v ha]
  simpa [val_ball] using neg_le_neg le

/-- The image at the combined depth is contained in the image
obtained by first working at depth n. The second map adds at most
the log volume of that first image relative to the ball at n. -/
theorem scalar_product (ha : a ≠ 0) (hb : b ≠ 0) (n k : ℕ) :
    (L).truncatedIndex (a • I₁) W k + (L).truncatedIndex (b • I₁) W n ≤
      (L).truncatedIndex ((a * b) • I₁) W (n+k) := by
  let u := (a • I₁).mapAlgebraMap R
  let t := (b • I₁).mapAlgebraMap R
  let D := (L).place.ball (n+k : ℕ) Unit
  let E := (L).place.ball n Unit
  let B := (L).place.ball k Unit
  have prod : ((a * b) • I₁).mapAlgebraMap R = u * t := by
    unfold u t mapAlgebraMap
    rw [← Matrix.map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul]
  have bound : val ((o).mapSup (u * t) D) ≤ val (((o).mapSup t E).mapSup u D) := by
    rw [← Sub.mapSup_mapSup (mem_hom_of_le_ball (le_refl D) le_rfl u)]
    exact val_mono (Sub.mapSup_mono (Sub.mapSup_mono le_rfl
      (ball_antitone (by simp))) le_rfl)
  have h := (Sub.conditions_sub_mem_Icc (u := u) (D := D)
    (Sub.right_le_mapSup o t E)).2
  have shift : val (E.mapSup u D) = val ((o).mapSup u B) - n := by
    have e := val_twist (n : ℤ) ((o).mapSup u B)
    rw [ValuedModule.Hom.app_mapSup, twist_ball, twist_ball] at e
    simpa [D,E,B] using e
  have step : val E = -(n : ℝ) := by simp [E,val_ball]
  unfold Sub.conditions at h
  rw [scalar_val A v ha, scalar_val A v hb, scalar_val A v (mul_ne_zero ha hb), prod]
  change -val ((o).mapSup u B) + -val ((o).mapSup t E) ≤ -val ((o).mapSup (u*t) D)
  linarith

theorem scalar_power (ha : a ≠ 0) (n t : ℕ) :
    (t : ℝ) * (L).truncatedIndex (a • I₁) W n ≤
      (L).truncatedIndex ((a ^ t) • I₁) W (t*n) := by
  induction t with
  | zero => simpa only [Nat.cast_zero,zero_mul] using
      (L).truncatedIndex_nonneg ((a^0) • I₁) W (0*n)
  | succ t ih =>
    rw [pow_succ', Nat.succ_mul,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (add_le_add le_rfl ih).trans (scalar_product A v ha (pow_ne_zero _ ha) _ _)

private theorem integer_size {N : ℕ} (pos : 0 < N) (t : ℕ) :
    (((N : 𝓞 K) ^ t) • I₁).hadamardSize ≤ t * Real.log N + Real.log 2 := by
  have base : (1 : ℝ) ≤ N := by exact_mod_cast pos
  have mag : house ((N:K) ^ t) = (N:ℝ) ^ t := by
    simpa using house_intCast (K := K) ((N:ℤ)^t)
  have high := one_le_pow₀ base (n := t)
  have le : (N:ℝ)^t + 1 ≤ (N:ℝ)^t * 2 := by linarith
  simp [hadamardSize,Tensor.mass,RingOfIntegers.coe_eq_algebraMap,mag]
  simpa only [Real.log_mul (show (N:ℝ)^t ≠ 0 by positivity) (by norm_num : (2:ℝ) ≠ 0),
    Real.log_pow] using Real.log_le_log (by positivity) le

/-- A finite sum of indices of a positive rational integer is
bounded by its logarithm. The source and kernel costs disappear
after division by the exponent. -/
theorem scalar_global {N : ℕ} (pos : 0 < N)
    (s : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) :
    ∑ w ∈ s, w.normalizedLogNorm *
      (A.lattices w).truncatedIndex ((N : 𝓞 K) • I₁) W n ≤ Real.log N := by
  let B : A.Definable := ⟨W, .top⟩
  let Z : A.Definable := ⟨(⊥ : A.M.Sub Unit), .bot⟩
  let h := ∑ w ∈ s, w.normalizedLogNorm *
    (A.lattices w).truncatedIndex ((N : 𝓞 K) • I₁) W n
  have nonzero : (N : 𝓞 K) ≠ 0 := by exact_mod_cast pos.ne'
  by_contra! gt
  obtain ⟨t,large⟩ := exists_nat_gt ((A.η B - A.η Z + Real.log 2) / (h - Real.log N))
  have ht := (div_lt_iff₀ (sub_pos.mpr gt)).mp large
  let u := (N : 𝓞 K) ^ t • I₁
  have ker : B.infKer u = Z :=
    GaussianModel.Definable.mk_congr (G := A.toGaussianModel) (injective_on A
      (u.mapAlgebraMap K) (S := W) (by rw [scalar_top A (pow_ne_zero t nonzero)]))
  have ge : t * h ≤ A.lattices.index s (t*n) u W := by
    unfold h GlobalLattices.index
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro w _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (scalar_power A w nonzero n t) w.normalizedLogNorm_pos.le
  have bound := A.η_infKer_add_le B u s (t*n)
  rw [ker] at bound
  change A.η Z + A.lattices.index s (t*n) u W ≤ A.η B + u.hadamardSize at bound
  have size : u.hadamardSize ≤ t * Real.log N + Real.log 2 := integer_size pos t
  linarith

/-- Each prime contributes exactly its share of the product formula
once the depth includes the full order. -/
theorem scalar_integer_le {N : ℕ} (pos : 0 < N) (n : ℕ) :
    (L).truncatedIndex ((N : 𝓞 K) • I₁) W n ≤ (divisor (N : 𝓞 K) v : ℝ) := by
  classical
  let a := (N : 𝓞 K)
  have ne : a ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  let s := insert v (divisor a).support
  choose e he mem using exists_divisor_eq a
  let m := max n (s.sup e)
  have low (w) (hw : w ∈ s) : (divisor a w : ℝ) ≤
      (A.lattices w).truncatedIndex (a • I₁) W m := by
    rw [he w,NNReal.coe_natCast]
    exact (scalar_lower A w ne (e w) (mem w)).trans
      ((A.lattices w).truncatedIndex_mono _ _ (le_max_of_le_right (Finset.le_sup hw)))
  have norm : normalizedLogAbsNorm (a : K) = Real.log N := by
    simp [a]
  have eq := normalizedLogAbsNorm_eq_sum_of_subset (u := a) (s := s)
    (Finset.subset_insert ..)
  by_contra! gt
  have strict : (divisor a v : ℝ) < (L).truncatedIndex (a • I₁) W m :=
    gt.trans_le ((L).truncatedIndex_mono _ _ (le_max_left ..))
  have lt : ∑ w ∈ s, w.normalizedLogNorm * (divisor a w : ℝ) <
      ∑ w ∈ s, w.normalizedLogNorm * (A.lattices w).truncatedIndex (a • I₁) W m :=
    sum_lt_sum (fun w hw => mul_le_mul_of_nonneg_left (low w hw) w.normalizedLogNorm_pos.le)
      ⟨v,mem_insert_self ..,mul_lt_mul_of_pos_left strict v.normalizedLogNorm_pos⟩
  rw [← eq,norm] at lt
  exact lt.not_ge (scalar_global A pos s m)

/-- The bound extends to every nonzero algebraic integer, since it
divides a positive rational integer. -/
theorem scalar_order (ha : a ≠ 0) (n : ℕ) :
    (L).truncatedIndex (a • I₁) W n ≤ (divisor a v : ℝ) := by
  obtain ⟨N,pos,⟨b,h⟩,_⟩ := exists_dvd_natCast_le_pow ha le_rfl
  have ne : a*b ≠ 0 := h ▸ (by exact_mod_cast pos.ne' : (N:𝓞 K) ≠ 0)
  have hb := right_ne_zero_of_mul ne
  obtain ⟨e,he,mem⟩ := exists_divisor_eq b v
  have le := (scalar_product A v ha hb e n).trans
    (by rw [← h]; exact scalar_integer_le A v pos (e+n) :
      (L).truncatedIndex ((a*b) • I₁) W (e+n) ≤ (divisor (N:𝓞 K) v : ℝ))
  rw [h,divisor_mul ne,Finsupp.add_apply,NNReal.coe_add,he,NNReal.coe_natCast] at le
  linarith [scalar_lower A v hb _ mem]

/-- The local index at every finite depth equals the order clipped
to that depth. This holds in every adelic model. -/
theorem scalar_exact (ha : a ≠ 0) (n : ℕ) :
    (L).truncatedIndex (a • I₁) W n = min (n : ℝ) (divisor a v : ℝ) := by
  apply le_antisymm (le_min (scalar_depth A v ha n) (scalar_order A v ha n))
  obtain ⟨e,he,mem⟩ := exists_divisor_eq a v
  rw [he,NNReal.coe_natCast, ← Nat.cast_min]
  exact (scalar_lower A v ha (min n e) (Ideal.pow_le_pow_right (min_le_right ..) mem)).trans
    ((L).truncatedIndex_mono _ _ (min_le_left ..))

end ArithmeticLine
