import QuotientScalars

/-!
# The cardinality of a principal ideal in a finite quotient

Count the image of multiplication by a after reduction
modulo a prime power. Its index is the norm of the sum
of the two ideals. The logarithm of its size gives
the same fraction as in the rank module.
-/

noncomputable section
open ValuedModule RankModule Matrix MetricLattice
namespace HeightGeometry.Tower

variable {O I J H : Type} [CommRing O] {M : RankModule O}
  [Fintype I] [Fintype J] [Fintype H]
open NumberField IsDedekindDomain
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
  {n : ℕ}
open Set
open scoped NNReal
local notation "Res(" n ")" => (𝓞 F ⧸ (HeightOneSpectrum.asIdeal v)^n)
local notation "mod₀(" n ")" => (Ideal.Quotient.mk ((HeightOneSpectrum.asIdeal v)^n))

theorem quotient_size (n : ℕ) :
    Nat.card Res(n) = Ideal.absNorm v.asIdeal ^ n := by
  rw [← map_pow,Ideal.absNorm_eq_index,AddSubgroup.index_eq_card]
  rfl

theorem quotient_finite (n : ℕ) : Finite Res(n) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero n v.ne_bot)

private theorem scalar_range {R : Type} [CommRing R] (a : R) :
    range (a * ·) = ((Ideal.span {a}).toAddSubgroup : Set R) := by
  change _ = (Ideal.span {a} : Set R)
  ext x
  rw [mem_range,SetLike.mem_coe,Ideal.mem_span_singleton]
  exact exists_congr fun _ => eq_comm

private theorem scalar_index {R T : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (h : Function.Surjective f) (a : R) :
    (Ideal.span {a} ⊔ RingHom.ker f).toAddSubgroup.index *
      Nat.card (range (f a * ·)) = Nat.card T := by
  rw [scalar_range,← Ideal.comap_map_of_surjective' f h,Ideal.map_span,image_singleton]
  have e := AddSubgroup.index_comap_of_surjective (Ideal.span {f a}).toAddSubgroup
    (f := f.toAddMonoidHom) h
  exact (congrArg (· * _) e).trans (Ideal.span {f a}).toAddSubgroup.index_mul_card

theorem multiple_size (a : 𝓞 F) (n : ℕ) :
    Ideal.absNorm (Ideal.span {a} ⊔ v.asIdeal^n) *
      Nat.card (range ((mod₀(n)) a * ·)) = Ideal.absNorm v.asIdeal ^ n := by
  have e := scalar_index mod₀(n) Ideal.Quotient.mk_surjective a
  rw [Ideal.mk_ker,quotient_size] at e
  rw [Ideal.absNorm_eq_index]
  exact e

theorem exact_layer {a : 𝓞 F} (ha : a ≠ 0) {e : ℕ} (h : divisor a v = e) :
    a ∉ v.asIdeal^(e+1) := by
  intro mem
  have g := (v.le_ord_iff_mem_pow (K := F) ha).mpr mem
  have eq : (v.ord (algebraMap (𝓞 F) F a) : ℝ) = (e:ℝ) := by
    simpa only [NNReal.coe_natCast] using! congrArg (fun x : ℝ≥0 => (x:ℝ)) h
  have k : ((e+1:ℕ):ℝ) ≤ (v.ord (algebraMap (𝓞 F) F a) : ℝ) := by exact_mod_cast g
  rw [eq,Nat.cast_add_one] at k
  exact (lt_add_one _).not_ge k

theorem scalar_count [NeZero n] (a : 𝓞 F) :
    Real.log (Nat.card (range ((mod₀(n)) a * ·))) = (n:ℝ) * v.logNorm * pivotPart n v a := by
  classical
  unfold pivotPart
  split
  · rename_i h
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr h]
  rename_i h
  have ne : a ≠ 0 := fun e => h (e ▸ (v.asIdeal^n).zero_mem)
  obtain ⟨k,eq,mem⟩ := exists_divisor_eq a v
  have le : k ≤ n := le_of_not_gt fun gt => h (Ideal.pow_le_pow_right gt.le mem)
  have q := multiple_size v a n
  rw [principal_mod_power v le mem (exact_layer v ne eq),map_pow] at q
  have pos : Ideal.absNorm v.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
  have r := congrArg (fun m : ℕ => Real.log (m:ℝ)) q
  rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr (pow_ne_zero k pos))
    (Nat.cast_ne_zero.mpr (right_ne_zero_of_mul (q.symm ▸ pow_ne_zero n pos))),
    Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow] at r
  rw [eq,NNReal.coe_natCast,HeightOneSpectrum.logNorm]
  have nz : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp
  linarith only [r]

end HeightGeometry.Tower
