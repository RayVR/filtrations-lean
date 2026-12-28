import ScalarIndex
import IndexComposition

/-!
# The order bounds every truncation for a rational integer

A positive excess at one prime would grow linearly
under powers. The global height bound on all powers
rules this out.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : HeightOneSpectrum (𝓞 F))
local notation "W" => (⊤ : A.M.Sub Unit)
local notation "L" => (LocalLattices.toIntegralStructure (A.lattices v))
local notation "P" => (LocalLattices.place (A.lattices v))
local notation "d(" a ")" => (a • (1 : Matrix Unit Unit (𝓞 F)))


theorem image_scalar {a : 𝓞 F} (ha : a ≠ 0) :
    (W).map ((d(a)).mapAlgebraMap F) = W := by
  have eq : (d(a)).mapAlgebraMap F = (a : F) • (1 : Matrix Unit Unit F) := by
    ext
    simp [Matrix.mapAlgebraMap]
  rw [eq,Sub.map_smul_of_isUnit (isUnit_iff_ne_zero.mpr
    (show (a:F) ≠ 0 by exact_mod_cast ha)),Sub.map_one]

theorem scalar_add {a b : 𝓞 F} (ha : a ≠ 0) (hb : b ≠ 0) (n k : ℕ) :
    (L).truncatedIndex d(a) W n + (L).truncatedIndex d(b) W k ≤
      (L).truncatedIndex d(a*b) W (n+k) := by
  have ker : ((W).map ((d(a)).mapAlgebraMap F)).infKer ((d(b)).mapAlgebraMap F) = ⊥ := by
    rw [image_scalar A ha]
    have e := dim_map_add_dim_infKer ((d(b)).mapAlgebraMap F) W
    rw [image_scalar A hb] at e
    exact (MetricLattice.eq_of_le_of_val_le bot_le (by
      rw [show val (⊥ : A.M.Sub Unit) = 0 from dim_bot]
      linarith only [e])).symm
  have h := JetGeometry.truncated_index_comp L d(a) W d(b) ker n k
  rw [image_scalar A ha,Matrix.smul_mul,Matrix.mul_smul,one_mul,smul_smul,mul_comm b a] at h
  exact h

theorem multiple_bound {a : 𝓞 F} (ha : a ≠ 0) (n j : ℕ) :
    ((j+1:ℕ):ℝ) * ((L).truncatedIndex d(a) W n - (divisor a v : ℝ)) ≤
      (L).truncatedIndex d(a^(j+1)) W (n+j*n) - (divisor (a^(j+1)) v : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have p := scalar_add A v (pow_ne_zero (j+1) ha) ha (n+j*n) n
    rw [pow_succ a (j+1),divisor_mul (mul_ne_zero (pow_ne_zero _ ha) ha),
      Finsupp.add_apply,NNReal.coe_add,Nat.succ_mul,← Nat.add_assoc]
    push_cast at ih ⊢
    linarith only [p,ih]

theorem integer_bound {q : ℕ} (hq : 0 < q) (n : ℕ) :
    (L).truncatedIndex d((q : 𝓞 F)) W n ≤ (divisor (q : 𝓞 F) v : ℝ) := by
  obtain ⟨E,h⟩ := JetGeometry.scalar_index_total A
  by_contra! gt
  let e := v.normalizedLogNorm *
    ((L).truncatedIndex d((q : 𝓞 F)) W n - (divisor (q : 𝓞 F) v : ℝ))
  have ge : 0 < e := mul_pos v.normalizedLogNorm_pos (sub_pos.mpr gt)
  obtain ⟨j,hj⟩ := exists_nat_gt (E / e)
  have lb : E < ((j+1:ℕ):ℝ) * e := (div_lt_iff₀ ge).mp
    (lt_trans hj (by exact_mod_cast Nat.lt_succ_self j))
  have p := multiple_bound A v (Nat.cast_ne_zero.mpr hq.ne' : (q:𝓞 F) ≠ 0) n j
  rw [← Nat.cast_pow] at p
  have u := le_ciSup (JetGeometry.scalar_finite A (q^(j+1)) v) (n+j*n)
  have g := h (q^(j+1)) (pow_pos hq _) {v}
  rw [Finset.sum_singleton] at g
  have k := mul_le_mul_of_nonneg_left (p.trans (sub_le_sub u le_rfl))
    v.normalizedLogNorm_pos.le
  unfold e at lb
  rw [mul_left_comm] at lb
  exact (lt_irrefl _ (lb.trans_le (k.trans g)))

end HeightGeometry.Tower
