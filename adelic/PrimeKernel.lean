import HarmonicLift

/-!
# The four-point equations in residue characteristic equal to the degree

At degree p the exponents 0 and p coincide in the residue field.
All the other exponents remain distinct. The parity split forces
each coefficient except the two endpoints to vanish. Thus a
nonzero solution reduces to the Frobenius map. The derivative
of the condition on the fourth mark still has full rank.
-/
noncomputable section
open Finset

namespace ArithmeticLine.Harmonic

variable {s k : ℕ} {K : Type} [Field K] [CharP K (k+s)] {c : ℕ → K}

private theorem interior {j : ℕ} (hj : j ∈ nodes s k) (ne : j ≠ 0) (nt : j ≠ k+s) :
    0 < j ∧ j < k+s := by
  simp only [nodes,mem_union,mem_Icc] at hj
  omega

private theorem interior_value {j : ℕ} (lo : 0 < j) (hi : j < k+s)
    {H : Finset ℕ} (sub : H ⊆ nodes s k) :
    value K (H.erase j) j ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro l hl
  obtain ⟨ne,mem⟩ := mem_erase.mp hl
  have bound : l ≤ k+s := by
    have h := sub mem
    simp only [nodes,mem_union,mem_Icc] at h
    omega
  apply sub_ne_zero.mpr
  intro eq
  rcases bound.eq_or_lt with rfl | lt
  · rw [CharP.cast_eq_zero K (k+s),CharP.cast_eq_zero_iff K (k+s)] at eq
    exact (Nat.le_of_dvd lo eq).not_gt hi
  exact ne (CharP.natCast_injOn_Iio K (k+s) lt hi eq.symm)

private theorem even_interior (hs : Even s) (hk : Odd k)
    {j : ℕ} (h : j ∈ (nodes s k).filter (fun j => Even (shift k j))) :
    0 < j ∧ j < k+s := by
  obtain ⟨node,par⟩ := mem_filter.mp h
  rw [Nat.even_iff] at hs par
  rw [Nat.odd_iff] at hk
  unfold shift at par
  split at par <;> exact interior node (by omega) (by omega)

/-- Over a field of characteristic p = k+s, the kernel at the harmonic
configuration consists of scalar multiples of X^p − 1 in the fibre at 1. -/
theorem prime_kernel (sep : s < k) (hs : Even s) (hk : Odd k) (large : 2 < k+s)
    (base : moments (nodes s k) s c)
    (twist : moments (nodes s k) s (fun j => c j * (-1)^shift k j)) :
    (∀ j ∈ nodes s k, j ≠ 0 → j ≠ k+s → c j = 0) ∧ c 0 + c (k+s) = 0 := by
  let S := nodes s k
  let T := S.filter (fun j => Even (shift k j))
  let G := S \ T
  have size : #T = s := even_card sep hs hk
  have sub : T ⊆ S := filter_subset _ _
  have card : #G = s+2 := by
    rw [show G = S \ T from rfl,card_sdiff_of_subset sub,size,show #S = _ from nodes_card sep]
    omega
  have two : (2:K) ≠ 0 := by
    rw [← Nat.cast_ofNat,ne_eq,CharP.cast_eq_zero_iff K (k+s)]
    exact fun h => (Nat.le_of_dvd (by decide) h).not_gt large
  have zero (j) (hj : j ∈ T) : c j = 0 := by
    have bounds := even_interior hs hk hj
    exact zero_block S (shift k) two size.le base twist hj (interior_value bounds.1 bounds.2 sub)
  have van : moments G s c := by
    intro P le
    refine (sum_subset (sdiff_subset : G ⊆ S) ?_).trans (base P le)
    intro j hj out
    have mem : j ∈ T := by_contra fun h => out (mem_sdiff.mpr ⟨hj,h⟩)
    rw [zero j mem,zero_mul]
  have z : 0 ∈ G := mem_sdiff.mpr ⟨mem_union_left _ (mem_Icc.mpr ⟨le_rfl,by omega⟩),
    fun h => (even_interior hs hk h).1.false⟩
  have top : k+s ∈ G := mem_sdiff.mpr ⟨mem_union_right _ (mem_Icc.mpr ⟨by omega,le_rfl⟩),
    fun h => (even_interior hs hk h).2.false⟩
  have vanish : value K (G.erase 0) 0 = 0 :=
    prod_eq_zero (mem_erase.mpr ⟨by omega,top⟩) (by rw [Nat.cast_zero,CharP.cast_eq_zero K (k+s),sub_zero])
  have mid (j) (hj : j ∈ S) (ne : j ≠ 0) (nt : j ≠ k+s) : c j = 0 := by
    by_cases h : j ∈ T
    · exact zero j h
    have bounds := interior hj ne nt
    have eq := proportional card van (mem_sdiff.mpr ⟨hj,h⟩) z
    rw [vanish,mul_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_right (interior_value bounds.1 bounds.2 sdiff_subset)
  refine ⟨mid,?_⟩
  have total := base ∅ (by simp)
  simp only [value,prod_empty,mul_one] at total
  rw [← add_sum_erase _ _ (mem_sdiff.mp z).1,
    sum_eq_single_of_mem (k+s) (mem_erase.mpr ⟨by omega,(mem_sdiff.mp top).1⟩)] at total
  · exact total
  intro j hj ne
  exact mid j (mem_erase.mp hj).2 (mem_erase.mp hj).1 ne

/-- The Euler test that kills the even block sees only the constant
coefficient. The top term has exponent zero in the residue field. -/
theorem prime_moment (sep : s < k) (hs : Even s) (hk : Odd k) (large : 2 < k+s)
    (base : moments (nodes s k) s c)
    (twist : moments (nodes s k) s (fun j => c j * (-1)^shift k j))
    (nonzero : ∃ j ∈ nodes s k, c j ≠ 0) :
    let T := (nodes s k).filter (fun j => Even (shift k j))
    ∑ j ∈ nodes s k, c j * (shift k j : K) * value K T j ≠ 0 := by
  intro T
  obtain ⟨mid,ends⟩ := prime_kernel sep hs hk large base twist
  have nz : c 0 ≠ 0 := by
    intro h
    rw [h,zero_add] at ends
    obtain ⟨j,hj,ne⟩ := nonzero
    exact ne (mid j hj (by rintro rfl; contradiction) (by rintro rfl; contradiction))
  have nzv : value K T 0 ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro l hl
    obtain ⟨lo,hi⟩ := even_interior hs hk hl
    rw [Nat.cast_zero,zero_sub,neg_ne_zero,ne_eq,CharP.cast_eq_zero_iff K (k+s)]
    exact fun h => (Nat.le_of_dvd lo h).not_gt hi
  have mem : 0 ∈ nodes s k := mem_union_left _ (mem_Icc.mpr ⟨le_rfl,by omega⟩)
  rw [sum_eq_single_of_mem 0 mem]
  · simpa [shift,show 0 < k by omega] using mul_ne_zero nz nzv
  intro j hj ne
  by_cases h : j = k+s
  · rw [h,shift,ite_eq_right (by omega),CharP.cast_eq_zero K (k+s),mul_zero,zero_mul]
  rw [mid j hj ne h,zero_mul,zero_mul]

end ArithmeticLine.Harmonic
