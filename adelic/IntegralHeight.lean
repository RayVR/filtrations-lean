import Lib.Height.Absolute

/-!
# The two terms of the projective height

In integral coordinates the finite places contribute the
negative logarithm of the norm of the coordinate ideal.
No assumption on the ideal class is necessary.
-/

noncomputable section
open NumberField Real Module Filter Function Topology

namespace HeightGeometry.Powers
variable {L : Type} [Field L] [NumberField L]
  {ι : Type} [Fintype ι] (x : ι → 𝓞 L)

def liftTuple : ι → L := fun i => x i

omit [NumberField L] [Fintype ι] in
theorem lift_ne (hx : x ≠ 0) : liftTuple x ≠ 0 := by
  intro e
  apply hx
  funext i
  exact NumberField.RingOfIntegers.coe_eq_zero_iff.mp (congrFun e i)

theorem index_pos (hx : x ≠ 0) :
    0 < Ideal.absNorm (Ideal.span (Set.range x)) := by
  have h := absNorm_mul_finprod_finitePlace_eq_one hx
  apply Nat.pos_of_ne_zero
  intro eq
  rw [eq,Nat.cast_zero,zero_mul] at h
  exact zero_ne_one h

theorem decomposition (hx : x ≠ 0) :
    absLogHeight (liftTuple x) =
      ((∑ v : InfinitePlace L, (v.mult:ℝ) * log (⨆ i, v (x i))) -
        log (Ideal.absNorm (Ideal.span (Set.range x)))) / (finrank ℚ L : ℝ) := by
  have p : 0 < (Ideal.absNorm (Ideal.span (Set.range x)) : ℝ) :=
    Nat.cast_pos.mpr (index_pos x hx)
  have f := absNorm_mul_finprod_finitePlace_eq_one hx
  have g : (∏ᶠ v : FinitePlace L, ⨆ i, v (x i)) =
      (Ideal.absNorm (Ideal.span (Set.range x)) : ℝ)⁻¹ := by
    rw [← one_div,eq_div_iff p.ne',mul_comm,f]
  have pos (v : InfinitePlace L) : 0 < (⨆ i, v ((x i) : L)) :=
    v.val.iSup_apply_pos (lift_ne x hx)
  have nz (v : InfinitePlace L) (_ : v ∈ Finset.univ) : (⨆ i, v (x i)) ^ v.mult ≠ 0 :=
    (pow_pos (pos v) _).ne'
  rw [absLogHeight_eq_logHeight_div_finrank,Height.logHeight_eq_log_mulHeight,
    NumberField.mulHeight_eq (lift_ne x hx)]
  unfold liftTuple
  rw [g,log_mul (Finset.prod_ne_zero_iff.mpr nz) (inv_ne_zero p.ne'),
    log_prod nz,log_inv,sub_eq_add_neg]
  simp only [log_pow]

theorem principal_log (a : 𝓞 L) (ha : a ≠ 0) :
    log (Ideal.absNorm (Ideal.span {a})) =
      ∑ v : InfinitePlace L, (v.mult:ℝ) * log (v a) := by
  have ne : (a:L) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha
  have nz (v : InfinitePlace L) (_ : v ∈ Finset.univ) : v a ^ v.mult ≠ 0 :=
    pow_ne_zero _ (v.val.ne_zero ne)
  have h := InfinitePlace.prod_eq_abs_norm (a:L)
  rw [← Algebra.coe_norm_int] at h
  have eq : (Ideal.absNorm (Ideal.span {a}) : ℝ) = ∏ v : InfinitePlace L, v a ^ v.mult := by
    rw [Ideal.absNorm_span_singleton,h]
    simp
  rw [eq,log_prod nz]
  simp only [log_pow]

end HeightGeometry.Powers
