import Mathlib

/-!
# The sign in the four-point interpolation problem

Write s = 2i and k = 2α+1 with α ≥ i. The possible exponents
in the denominator and numerator are [0,s] and [k,k+s].
In the equation N(t)-tD(t) = 0 the lower exponents gain one.
At t = -1 the even shifted exponents disappear from the kernel.
The derivative in t is nonzero by a sign computation over ℚ.
-/

noncomputable section

open Finset

namespace ArithmeticLine.Harmonic

/-- Exponents of the two disjoint blocks of coefficients. -/
def nodes (s k : ℕ) := Icc 0 s ∪ Icc k (k+s)

/-- The exponent in the value of the moving fibre equation.
The factor t in tD(t) raises the exponents of the lower block. -/
def shift (k j : ℕ) := if j < k then j+1 else j

/-- The nodal polynomial of S at the integer j. -/
def value (R : Type) [CommRing R] (S : Finset ℕ) (j : ℕ) : R :=
  ∏ l ∈ S, ((j : R) - l)

variable {s k j : ℕ}

theorem value_mem {R : Type} [CommRing R] {S : Finset ℕ} (h : j ∈ S) :
    value R S j = 0 := prod_eq_zero h (sub_self _)

theorem value_ne {R : Type} [CommRing R] [IsDomain R] [CharZero R] {S : Finset ℕ}
    (h : j ∉ S) : value R S j ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hl => sub_ne_zero.mpr
    (fun e => h (Nat.cast_injective (R := R) e ▸ hl))

theorem nodes_card (sep : s < k) : #(nodes s k) = 2*s+2 := by
  have disj : Disjoint (Icc 0 s) (Icc k (k+s)) := by
    simp only [disjoint_left,mem_Icc]; omega
  unfold nodes
  rw [card_union_of_disjoint disj,Nat.card_Icc,Nat.card_Icc]
  omega

/-- Exactly s exponents have even shifted parity. -/
theorem even_card (sep : s < k) (hs : Even s) (hk : Odd k) :
    #((nodes s k).filter (fun j => Even (shift k j))) = s := by
  let f (j : ℕ) := 2*j+1
  let g (j : ℕ) := k+(2*j+1)
  have eq : (nodes s k).filter (fun j => Even (shift k j)) =
      (range (s/2)).image f ∪ (range (s/2)).image g := by
    ext j
    simp only [nodes,mem_filter,mem_union,mem_Icc,mem_image,mem_range,Nat.even_iff,shift,f,g]
    rw [Nat.even_iff] at hs
    rw [Nat.odd_iff] at hk
    constructor
    · rintro ⟨h,e⟩
      split at e
      · exact Or.inl ⟨j/2,by omega,by omega⟩
      exact Or.inr ⟨(j-k)/2,by omega,by omega⟩
    rintro (⟨l,hl,rfl⟩|⟨l,hl,rfl⟩) <;> (constructor; · omega) <;> split <;> omega
  have disj : Disjoint ((range (s/2)).image f) ((range (s/2)).image g) := by
    simp only [disjoint_left,mem_image,mem_range,f,g]
    rintro _ ⟨l,hl,rfl⟩ ⟨u,hu,e⟩
    omega
  have fi : Function.Injective f := by intro a b h; unfold f at h; omega
  have gi : Function.Injective g := by intro a b h; unfold g at h; omega
  rw [eq,card_union_of_disjoint disj,card_image_of_injective _ fi,card_image_of_injective _ gi,
    card_range,Nat.even_iff] at *
  omega

private theorem sign_value (S : Finset ℕ) (j : ℕ) :
    0 < (-1 : ℚ)^#(S.filter (j < ·)) * value ℚ (S.erase j) j := by
  let P := (S.erase j).filter (j < ·)
  let Q := (S.erase j).filter (fun m => ¬j < m)
  have e : S.filter (j < ·) = P := by
    ext m
    simp only [P,mem_filter,mem_erase]
    exact ⟨fun h => ⟨⟨h.2.ne',h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  have split : value ℚ (S.erase j) j = value ℚ P j * value ℚ Q j :=
    (prod_filter_mul_prod_filter_not (S.erase j) (j < ·) (fun m => (j : ℚ)-m)).symm
  have eq : (-1 : ℚ)^#P * value ℚ P j = ∏ m ∈ P, ((m : ℚ)-j) := by
    rw [value,← prod_neg]
    simp
  rw [e,split,← mul_assoc,eq]
  refine mul_pos (prod_pos ?_) (prod_pos ?_)
  · intro m hm
    exact sub_pos.mpr (Nat.cast_lt.mpr (mem_filter.mp hm).2)
  intro m hm
  obtain ⟨hm,le⟩ := mem_filter.mp hm
  exact sub_pos.mpr (Nat.cast_lt.mpr (lt_of_le_of_ne (not_lt.mp le) (mem_erase.mp hm).1))

private theorem below (sep : s < k) (lo : j ≤ s) :
    #((nodes s k).filter (j < ·)) = (s-j)+(s+1) := by
  have e : (nodes s k).filter (j < ·) = Ioc j s ∪ Icc k (k+s) := by
    ext l
    simp only [nodes,mem_filter,mem_union,mem_Icc,mem_Ioc]
    omega
  have ds : Disjoint (Ioc j s) (Icc k (k+s)) := by
    simp only [disjoint_left,mem_Ioc,mem_Icc]; omega
  rw [e,card_union_of_disjoint ds,Nat.card_Ioc,Nat.card_Icc]
  omega

private theorem above (sep : s < k) (hi : k ≤ j) :
    #((nodes s k).filter (j < ·)) = k+s-j := by
  have e : (nodes s k).filter (j < ·) = Ioc j (k+s) := by
    ext l
    simp only [nodes,mem_filter,mem_union,mem_Icc,mem_Ioc]
    omega
  rw [e,Nat.card_Ioc]

/-- The terms in the first variation all have one sign after
subtraction of the constant s+1. The end term is strictly positive. -/
theorem positive_variation (sep : s < k) (hs : Even s) (hk : Odd k) (degree : 1 < k+s) :
    let S := nodes s k
    let T := S.filter (fun j => Even (shift k j))
    0 < ∑ j ∈ S, ((shift k j : ℚ) - (s+1 : ℚ)) * value ℚ T j ^ 2 /
      value ℚ (S.erase j) j := by
  intro S T
  obtain hs := Nat.even_iff.mp hs
  obtain hk := Nat.odd_iff.mp hk
  have pos (j : ℕ) (hj : j ∈ S) (odd : ¬Even (shift k j)) :
      0 ≤ ((shift k j : ℚ) - (s+1 : ℚ)) / value ℚ (S.erase j) j := by
    have sign := sign_value (nodes s k) j
    have no := Nat.even_iff.not.mp odd
    rcases mem_union.mp hj with lo|hi
    · have l := (mem_Icc.mp lo).2
      have e : shift k j = j+1 := ite_eq_left (by omega)
      rw [e] at no ⊢
      rw [below sep l,Odd.neg_one_pow (show Odd (s-j+(s+1)) by rw [Nat.odd_iff]; omega),
        neg_one_mul,neg_pos] at sign
      exact div_nonneg_of_nonpos (sub_nonpos.mpr (by exact_mod_cast Nat.add_le_add_right l 1)) sign.le
    obtain ⟨h,l⟩ := mem_Icc.mp hi
    have e : shift k j = j := ite_eq_right (not_lt.mpr h)
    rw [e] at no ⊢
    rw [above sep h,Even.neg_one_pow (show Even (k+s-j) by rw [Nat.even_iff]; omega),
      one_mul] at sign
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (show s+1 ≤ j by omega))) sign.le
  apply sum_pos'
  · intro j hj
    by_cases even : Even (shift k j)
    · have zero : value ℚ T j = 0 := value_mem (mem_filter.mpr ⟨hj,even⟩)
      simp [zero]
    rw [mul_div_right_comm]
    exact mul_nonneg (pos j hj even) (sq_nonneg _)
  have top : k+s ∈ S := mem_union_right _ (mem_Icc.mpr ⟨by omega,le_rfl⟩)
  refine ⟨k+s,top,?_⟩
  have e : shift k (k+s) = k+s := ite_eq_right (by omega)
  have out : k+s ∉ T := by
    intro h
    have := (mem_filter.mp h).2
    rw [e,Nat.even_iff] at this
    omega
  have sign := sign_value (nodes s k) (k+s)
  rw [above sep (by omega : k ≤ k+s),tsub_self,pow_zero,one_mul] at sign
  rw [e]
  exact div_pos (mul_pos (sub_pos.mpr (by exact_mod_cast (show s+1 < k+s by omega)))
    (sq_pos_of_ne_zero (value_ne out))) sign

end ArithmeticLine.Harmonic
