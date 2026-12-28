import Integral
import IntegerFactors
import Support

/-!
# Reconstruction of the normalized radical from cotangent fibres

An integer germ has a termwise radical. Forget the representatives.
Test a maximal ideal if it lies over zero in the low integers
and some member has nonzero differential in the residue field.
The least growth of an integer vanishing on these points of x
is the growth of the radical of x.
-/

noncomputable section

open Filter Hyperrat Set UniqueFactorizationMonoid TensorProduct Topology
open scoped NNReal

namespace ArithmeticLine

variable {ι : Type} {U : Ultrafilter ι} {L : U.Scale}
local notation "A" => (integers L)
local notation "K" => (Hyperrat L)
local notation "B" => (lowIntegers L)

variable {x r : integers L} {n : ι → ℤ}

/-- Termwise radicals have bounded height. -/
theorem radical_germ (hn : ↑(fun i => (n i : ℚ)) = (x : Hyperrat L).val) (ne : x ≠ 0) :
    ∃ r : A, ↑(fun i => ((radical (n i) : ℤ) : ℚ)) = (r : K).val :=
  divisor_germ hn ne (.of_forall fun _ => radical_dvd_self)

private theorem square_decomposition (hn : ↑(fun i => (n i : ℚ)) = (x : Hyperrat L).val)
    (ne : x ≠ 0) (hr : ↑(fun i => ((radical (n i) : ℤ) : ℚ)) = (r : Hyperrat L).val)
    (d : A) (dvd : d ∣ x) : ∃ s t : A, s ∣ r ∧ t^2*s = d := by
  obtain ⟨m,hm : ↑(fun i => (m i : ℚ)) = (d : K).val⟩ := d.2
  choose v u eq sf using fun i => exists_sq_mul_squarefree (m i)
  have dn : d ≠ 0 := by rintro rfl; exact ne (zero_dvd_iff.mp dvd)
  obtain ⟨s,hs⟩ := divisor_germ (m := u) hm dn (.of_forall fun i => by
    rw [← eq i]; exact dvd_mul_left _ _)
  obtain ⟨t,ht⟩ := divisor_germ (m := v) hm dn (.of_forall fun i => by
    rw [← eq i,pow_two]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  refine ⟨s,t,?_,?_⟩
  · apply (integer_dvd_iff (n := fun i => radical (n i)) hs hr).mpr
    have nz : (x : K) ≠ 0 := fun h => ne (Subtype.ext h)
    filter_upwards [(integer_dvd_iff hm hn).mp dvd,(ne_zero_iff hn).mp nz] with i di ni
    apply (dvd_radical_iff (sf i).isRadical (by exact_mod_cast ni : n i ≠ 0)).mpr
    apply dvd_trans _ di
    rw [← eq i]
    exact dvd_mul_left _ _
  apply Subtype.ext
  rw [pow_two]
  apply (Hyperrat.eq_iff (coe_mul (coe_mul ht ht) hs) hm).mpr
  exact .of_forall fun i => by exact_mod_cast (show v i*v i*u i = m i by rw [← sq,eq])

/-- Reduction at any ideal that meets the nonzero low integers
kills every relative form. In particular, no fixed prime survives. -/
theorem fibre_zero {M : Ideal A} {b : A} (hb : b ∈ B) (bn : b ≠ 0) (bm : b ∈ M)
    (η : KaehlerDifferential B A) :
    (1 : A ⧸ M) ⊗ₜ[A] η = 0 := by
  obtain ⟨ω,rfl⟩ := (integer_cotangent hb bn).surjective η
  rw [← TensorProduct.smul_tmul,Algebra.smul_def,mul_one,Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem.mpr bm,TensorProduct.zero_tmul]

/-- A point with a nonzero normal differential lies over the generic
point of the low integers. -/
theorem avoids_constants {M : Ideal A}
    (test : ∃ y ∈ M, (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A y ≠ 0) :
    ∀ b : B, algebraMap B A b ∈ M → b = 0 := by
  obtain ⟨y,_,nz⟩ := test
  intro b hb
  by_contra ne
  have bw : (b : A) ≠ 0 := fun h => ne (Subtype.ext h)
  exact nz (fibre_zero b.2 bw hb _)

/-- The maximal ideals on which the first differential test is nonzero
determine the radical ideal after inversion of nonzero low integers. -/
theorem radical_by_fibres (hn : ↑(fun i => (n i : ℚ)) = (x : Hyperrat L).val)
    (ne : x ≠ 0) (hr : ↑(fun i => ((radical (n i) : ℤ) : ℚ)) = (r : Hyperrat L).val)
    (a : A) :
    (∃ b ∈ B, b ≠ 0 ∧ r ∣ b * a) ↔
    ∀ M : Ideal A, M.IsMaximal → (∀ b : B, algebraMap B A b ∈ M → b = 0) →
      x ∈ M → (∃ y ∈ M, (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A y ≠ 0) → a ∈ M := by
  have := integers_bezout L
  apply cotangent_support B _ _ (square_decomposition hn ne hr)
  · exact integer_squarefree (n := fun i => radical (n i)) hr (.of_forall fun _ => squarefree_radical)
  exact (integer_dvd_iff (m := fun i => radical (n i)) hr hn).mpr
    (.of_forall fun _ => radical_dvd_self)

theorem growth_dvd {r z : integers L} (d : r ∣ z) (nz : z ≠ 0) :
    growthRate (r : Hyperrat L) ≤ growthRate (z : Hyperrat L) := by
  obtain ⟨q,rfl⟩ := d
  have ne : (q : K) ≠ 0 := fun eq => nz (by rw [show q = 0 from Subtype.ext eq,mul_zero])
  change growthRate (r : K) ≤ growthRate ((r : K) * (q : K))
  rw [map_mul]
  exact le_mul_of_one_le_right (zero_le) (one_le_growthRate_of_mem_integers q.2 ne)

/-- The log rate of an integer equals the limit of the scaled log absolute values. -/
theorem normalized_log (hn : ↑(fun i => (n i : ℚ)) = (x : Hyperrat L).val)
    (ne : x ≠ 0) :
    Tendsto (fun i => Real.log |(n i : ℝ)| / L.val i) U
      (𝓝 (Real.log (growthRate (x : Hyperrat L)))) := by
  have nz : (x : K) ≠ 0 := fun e => ne (Subtype.ext e)
  have pos : (0 : ℝ) < growthRate (x : K) :=
    NNReal.coe_pos.mpr (zero_lt_one.trans_le (one_le_growthRate_of_mem_integers x.2 nz))
  refine ((tendsto_growthRate hn).log pos.ne').congr' ?_
  filter_upwards [(ne_zero_iff hn).mp nz] with i hi
  have h : (n i : ℝ) ≠ 0 := by exact_mod_cast hi
  simp only [Rat.cast_intCast,Real.log_rpow (abs_pos.mpr h),div_eq_mul_inv,mul_comm]

/-- Any integer that vanishes at the selected points has at least
the growth of the termwise radical. -/
theorem growth_of_cover (hn : ↑(fun i => (n i : ℚ)) = (x : Hyperrat L).val)
    (ne : x ≠ 0) (hr : ↑(fun i => ((radical (n i) : ℤ) : ℚ)) = (r : Hyperrat L).val)
    {a : A} (na : a ≠ 0)
    (covers : ∀ M : Ideal A, M.IsMaximal → (∀ b : B, algebraMap B A b ∈ M → b = 0) →
      x ∈ M → (∃ z ∈ M, (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A z ≠ 0) → a ∈ M) :
    growthRate (r : K) ≤ growthRate (a : K) := by
  obtain ⟨b,hb,bn,dvd⟩ := (radical_by_fibres hn ne hr a).mpr covers
  have le := growth_dvd dvd (mul_ne_zero bn na)
  have bs : (b : K) ∈ smallHeightField L := hb
  change growthRate (r : K) ≤ growthRate ((b : K) * (a : K)) at le
  rw [map_mul] at le
  exact le.trans (mul_le_of_le_one_left zero_le bs.2)

/-- The least log growth of a nonzero integer on all the selected
maximal ideals equals the normalized log radical. The minimum is
attained by the sequence of ordinary integer radicals. -/
theorem radical_minimum (hn : ↑(fun i => (n i : ℚ)) = (x : Hyperrat L).val)
    (ne : x ≠ 0) :
    ∃ t : ℝ, Tendsto (fun i => Real.log |((radical (n i) : ℤ) : ℝ)| / L.val i) U (𝓝 t) ∧
      IsLeast {u : ℝ | ∃ a : A, a ≠ 0 ∧ u = Real.log (growthRate (a : K)) ∧
        ∀ M : Ideal A, M.IsMaximal → x ∈ M → (∃ y ∈ M, (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A y ≠ 0) → a ∈ M} t := by
  obtain ⟨r,hr⟩ := radical_germ hn ne
  have nz : (r : K) ≠ 0 := (ne_zero_iff hr).mpr (.of_forall fun _ =>
    Int.cast_ne_zero.mpr radical_ne_zero)
  have nr : r ≠ 0 := fun eq => nz (congrArg Subtype.val eq)
  refine ⟨_,normalized_log (n := fun i => radical (n i)) hr nr,⟨r,nr,rfl,?_⟩,?_⟩
  · intro M mx mem test
    exact (radical_by_fibres hn ne hr r).mp ⟨1,one_mem _,one_ne_zero,by simp⟩
      M mx (avoids_constants test) mem test
  rintro _ ⟨a,na,rfl,h⟩
  have le := growth_of_cover hn ne hr na (fun M mx _ => h M mx)
  exact Real.log_le_log (NNReal.coe_pos.mpr (zero_lt_one.trans_le
    (one_le_growthRate_of_mem_integers r.2 nz))) (NNReal.coe_le_coe.mpr le)

end ArithmeticLine
