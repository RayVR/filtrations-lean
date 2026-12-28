import Lib.Valuation.AbsoluteValue.Hyperrat
import Squarefree

/-!
# Bézout identities and squarefree factors for integer germs

The field construction provides a bounded Bézout identity for each
fraction. This gives the Bézout property for the ring of integer
germs. Divisibility and squarefree decompositions pass from the terms
to the germs because divisors of a nonzero integer have bounded height.
-/

noncomputable section

open Filter Hyperrat Set UniqueFactorizationMonoid

namespace ArithmeticLine

variable {ι : Type} {U : Ultrafilter ι} {L : U.Scale}
local notation "A" => (integers L)
local notation "K" => (Hyperrat L)

variable (L) in
/-- Every pair generates a principal ideal. The denominator of
x/y gives a common divisor y/den(x/y) and a Bézout identity. -/
theorem integers_bezout : IsBezout (integers L) := by
  apply IsBezout.iff_span_pair_isPrincipal.mpr
  intro x y
  by_cases zero : (y : K) = 0
  · have eq : y = 0 := Subtype.ext zero
    rw [eq]
    exact ⟨⟨x,by simp [Ideal.span_insert]⟩⟩
  let e : K := x / (y : K)
  obtain ⟨m,hm,hq⟩ := exists_inv_den_sub_mul_mem e
  let u : A := ⟨m,hm⟩
  let v : A := ⟨(den e)⁻¹ - m*e,hq⟩
  let d := u*x+v*y
  have ed : (d : K) = (y : K) / den e := by
    change m*x + ((den e)⁻¹ - m*e)*y = _
    rw [sub_mul,mul_assoc m e,show e * (y : K) = x from div_mul_cancel₀ _ zero]
    ring
  refine ⟨⟨d,le_antisymm (Ideal.span_le.mpr ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_pair.mpr ⟨u,v,rfl⟩))⟩⟩
  intro z hz
  apply Ideal.mem_span_singleton.mpr
  rcases Set.mem_insert_iff.mp hz with rfl | h
  · refine ⟨⟨_,den_mul_mem (e := e)⟩,Subtype.ext ?_⟩
    change _ = (d : K) * (den e * e)
    rw [ed,← mul_assoc,div_mul_cancel₀ _ den_ne_zero,mul_comm]
    exact (div_mul_cancel₀ _ zero).symm
  obtain rfl := Set.mem_singleton_iff.mp h
  refine ⟨⟨_,den_mem_integers (e := e)⟩,Subtype.ext ?_⟩
  change _ = (d : K) * den e
  rw [ed,div_mul_cancel₀ _ den_ne_zero]

variable {x y : integers L} {m n : ι → ℤ}

/-- Integer divisibility is equivalent to divisibility at almost all indices. -/
theorem integer_dvd_iff (hm : ↑(fun i => (m i : ℚ)) = (x : Hyperrat L).val)
    (hn : ↑(fun i => (n i : ℚ)) = (y : Hyperrat L).val) :
    x ∣ y ↔ ∀ᶠ i in U, m i ∣ n i := by
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨t,ht : ↑(fun i => (t i : ℚ)) = q.val.val⟩ := q.2
    have eq := (Hyperrat.eq_iff hn (coe_mul hm ht)).mp rfl
    filter_upwards [eq] with i hi
    exact ⟨t i,by exact_mod_cast hi⟩
  intro dvd
  by_cases zero : (x : K) = 0
  · have ex := (Hyperrat.eq_iff hm (show ↑(fun _ : ι => (0 : ℚ)) = (0 : K).val from rfl)).mp zero
    have ey : (y : K) = 0 := by
      apply (Hyperrat.eq_iff hn (show ↑(fun _ : ι => (0 : ℚ)) = (0 : K).val from rfl)).mpr
      filter_upwards [ex,dvd] with i hi hd
      have mi : m i = 0 := by exact_mod_cast hi
      simpa [mi] using hd
    rw [show y = 0 from Subtype.ext ey]
    exact dvd_zero _
  have mem : (y : K) / x ∈ integers L := by
    rw [mem_integers_iff (coe_div hn hm)]
    filter_upwards [dvd,(ne_zero_iff hm).mp zero] with i hi nz
    obtain ⟨z,hz⟩ := hi
    rw [hz,Int.cast_mul,mul_div_cancel_left₀ _ nz]
    exact isIntegral_intCast _
  exact ⟨⟨_,mem⟩,Subtype.ext (mul_div_cancel₀ _ zero).symm⟩

/-- A divisor of an integer of bounded height also has bounded height. -/
theorem divisor_germ (hn : ↑(fun i => (n i : ℚ)) = (y : Hyperrat L).val)
    (ne : y ≠ 0) (dvd : ∀ᶠ i in U, m i ∣ n i) :
    ∃ x : A, ↑(fun i => (m i : ℚ)) = (x : Hyperrat L).val := by
  have nz : (y : K) ≠ 0 := fun e => ne (Subtype.ext e)
  have le : ∀ᶠ i in U, |((m i : ℚ) : ℝ)| ≤ |((n i : ℚ) : ℝ)| := by
    filter_upwards [dvd,(ne_zero_iff hn).mp nz] with i d hi
    have h := Int.natAbs_le_of_dvd_ne_zero d (by exact_mod_cast hi)
    have h' : |m i| ≤ |n i| := by
      simpa using (Int.ofNat_le.mpr h)
    exact_mod_cast h'
  obtain ⟨x,hx,e⟩ := exists_mem_integers_coe_eq (x := fun i => (m i : ℚ))
    (.of_forall fun i => isIntegral_intCast _) hn (L.const_isLittleO 0).isBigO (by simpa using le)
  exact ⟨⟨x,hx⟩,e⟩

/-- Termwise squarefreeness suffices for squarefreeness in the ring. -/
theorem integer_squarefree (hn : ↑(fun i => (n i : ℚ)) = (y : Hyperrat L).val)
    (sf : ∀ᶠ i in U, Squarefree (n i)) : Squarefree y := by
  intro x hx
  obtain ⟨m,hm : ↑(fun i => (m i : ℚ)) = (x : Hyperrat L).val⟩ := x.2
  have prod : ↑(fun i => ((m i * m i : ℤ) : ℚ)) = (x*x).val.val := by
    simp only [Int.cast_mul]
    exact coe_mul hm hm
  have dvd := (integer_dvd_iff (x := x*x) prod hn).mp hx
  have one : ↑(fun _ : ι => ((1 : ℤ) : ℚ)) = (1 : A).val.val := by
    simp only [Int.cast_one]; rfl
  apply isUnit_iff_dvd_one.mpr
  apply (integer_dvd_iff (m := m) (n := fun _ => 1) hm one).mpr
  filter_upwards [sf,dvd] with i hi d
  exact (hi (m i) d).dvd

end ArithmeticLine
