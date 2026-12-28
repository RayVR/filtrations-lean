import Alternation

/-!
# The missing moment at the harmonic configuration

The conditions at 1 and -1 split by parity. The even shifted
block vanishes. On the other block the coefficients are proportional
to the Lagrange weights. Pair the first variation with the polynomial
that kills the even block. Its value is a nonzero multiple of a
positive rational number.
-/

noncomputable section

open Finset

namespace ArithmeticLine.Harmonic

/-- Vanishing of the moments of orders zero through s. The tests
are products of at most s linear factors. -/
def moments {R : Type} [CommRing R] (S : Finset ℕ) (s : ℕ) (c : ℕ → R) : Prop :=
  ∀ T : Finset ℕ, #T ≤ s → ∑ j ∈ S, c j * value R T j = 0

variable {K : Type} [Field K] [CharZero K] {c : ℕ → K}
variable {s k : ℕ}

omit [CharZero K] in
theorem proportional {G : Finset ℕ} (size : #G = s+2)
    (van : moments G s c) {i j : ℕ} (hi : i ∈ G) (hj : j ∈ G) :
    c i * value K (G.erase i) i = c j * value K (G.erase j) j := by
  by_cases eq : i = j
  · rw [eq]
  let H := (G.erase i).erase j
  have hji := mem_erase.mpr ⟨Ne.symm eq,hj⟩
  have hij := mem_erase.mpr ⟨eq,hi⟩
  have hc : #H ≤ s := by
    unfold H
    rw [card_erase_of_mem hji,card_erase_of_mem hi,size]
    omega
  have z : ∑ n ∈ H, c n * value K H n = 0 := sum_eq_zero fun n hn =>
    by rw [value_mem hn,mul_zero]
  have el := van H hc
  rw [← add_sum_erase _ _ hi,← add_sum_erase (G.erase i) _ hji,z,add_zero] at el
  have fi : value K (G.erase i) i = value K H i * (i-j : K) :=
    (prod_erase_mul _ _ hji).symm
  have fj : value K (G.erase j) j = value K H j * (j-i : K) := by
    unfold H
    rw [erase_right_comm]
    exact (prod_erase_mul _ _ hij).symm
  rw [fi,fj]
  linear_combination ((i : K)-j)*el

omit [CharZero K] in
theorem zero_block (S : Finset ℕ) (f : ℕ → ℕ) (two : (2 : K) ≠ 0)
    (size : #(S.filter fun j => Even (f j)) ≤ s)
    (base : moments S s c) (twist : moments S s (fun j => c j * (-1)^f j))
    {j : ℕ} (hj : j ∈ S.filter fun j => Even (f j))
    (v : value K ((S.filter fun j => Even (f j)).erase j) j ≠ 0) : c j = 0 := by
  let H := (S.filter fun j => Even (f j)).erase j
  have le : #H ≤ s := (card_le_card (erase_subset _ _)).trans size
  have eq := congrArg₂ (· + ·) (base H le) (twist H le)
  dsimp only at eq
  rw [← sum_add_distrib,sum_eq_single_of_mem j (mem_filter.mp hj).1] at eq
  · rw [(mem_filter.mp hj).2.neg_one_pow,mul_one,add_zero,← two_mul] at eq
    exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left two)).resolve_right v
  intro a ha ne
  by_cases par : Even (f a)
  · have mem : a ∈ H := mem_erase.mpr ⟨ne,mem_filter.mpr ⟨ha,par⟩⟩
    rw [value_mem mem,mul_zero,mul_zero,add_zero]
  rw [(Nat.not_even_iff_odd.mp par).neg_one_pow]
  ring

private theorem full_weights (sep : s < k) (hs : Even s) (hk : Odd k)
    (base : moments (nodes s k) s c)
    (twist : moments (nodes s k) s (fun j => c j * (-1)^shift k j))
    (nonzero : ∃ j ∈ nodes s k, c j ≠ 0) :
    let S := nodes s k
    let T := S.filter (fun j => Even (shift k j))
    ∃ C : K, C ≠ 0 ∧ ∀ j ∈ S,
      c j * value K (S.erase j) j = C * value K T j := by
  intro S T
  let G := S \ T
  have size : #T = s := even_card sep hs hk
  have sub : T ⊆ S := filter_subset _ _
  have card : #G = s+2 := by
    rw [show G = S \ T from rfl,card_sdiff_of_subset sub,size,show #S = _ from nodes_card sep]
    omega
  have zero (j) (hj : j ∈ T) : c j = 0 :=
    zero_block S (shift k) (by norm_num) size.le base twist hj (value_ne (notMem_erase _ _))
  have vanish : moments G s c := by
    intro P le
    refine (sum_subset (sdiff_subset : G ⊆ S) ?_).trans (base P le)
    intro j hj out
    have mem : j ∈ T := by_contra fun h => out (mem_sdiff.mpr ⟨hj,h⟩)
    rw [zero j mem,zero_mul]
  obtain ⟨i,hi,ne⟩ := nonzero
  have ig : i ∈ G := mem_sdiff.mpr ⟨hi,fun m => ne (zero _ m)⟩
  refine ⟨c i*value K (G.erase i) i,mul_ne_zero ne (value_ne (notMem_erase _ _)),?_⟩
  intro j hj
  by_cases m : j ∈ T
  · rw [zero j m,value_mem m,zero_mul,mul_zero]
  have jg : j ∈ G := mem_sdiff.mpr ⟨hj,m⟩
  have union : S.erase j = (G.erase j) ∪ T := by
    ext h
    have incl : h ∈ T → h ∈ S := fun mem => sub mem
    simp only [G,mem_erase,mem_union,mem_sdiff]
    by_cases eq : h = j
    · simp [eq,m]
    tauto
  have ds : Disjoint (G.erase j) T := disjoint_left.mpr fun _ h =>
    (mem_sdiff.mp (mem_erase.mp h).2).2
  have v : value K (S.erase j) j = value K (G.erase j) j * value K T j := by
    rw [union,value,prod_union ds]
    rfl
  rw [v,← mul_assoc,proportional card vanish jg ig]

private theorem cast_value (S : Finset ℕ) (j : ℕ) :
    ((value ℚ S j : ℚ) : K) = value K S j := by
  simp [value]

/-- The one additional scalar equation for a moving fourth mark
is incompatible with every nonzero solution at the harmonic nodes. -/
theorem missing_moment (sep : s < k) (hs : Even s) (hk : Odd k) (degree : 1 < k+s)
    (base : moments (nodes s k) s c)
    (twist : moments (nodes s k) s (fun j => c j * (-1)^shift k j))
    (nonzero : ∃ j ∈ nodes s k, c j ≠ 0) :
    let S := nodes s k
    let T := S.filter (fun j => Even (shift k j))
    ∑ j ∈ S, c j * (shift k j : K) * value K T j ≠ 0 := by
  intro S T
  obtain ⟨C,nz,eq⟩ := full_weights sep hs hk base twist nonzero
  let f (j : ℕ) := ((shift k j : ℚ)-(s+1 : ℚ)) * value ℚ T j ^ 2 / value ℚ (S.erase j) j
  have pos : 0 < ∑ j ∈ S, f j := positive_variation sep hs hk degree
  have ne : (↑(∑ j ∈ S, f j) : K) ≠ 0 := Rat.cast_ne_zero.mpr pos.ne'
  have row (j : ℕ) (hj : j ∈ S) :
      c j * (shift k j : K) * value K T j - ((s : K)+1) * (c j * value K T j) =
        C * (f j : K) := by
    have nd : value K (S.erase j) j ≠ 0 := value_ne (notMem_erase _ _)
    simp only [f,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_one,
      Rat.cast_natCast,Rat.cast_pow,cast_value]
    rw [← mul_div_assoc,(eq_div_iff nd)]
    linear_combination ((shift k j : K) - (s+1)) * value K T j * eq j hj
  have total := sum_congr (s₁ := S) rfl row
  rw [sum_sub_distrib,← mul_sum,base T (even_card sep hs hk).le,mul_zero,sub_zero,
    ← mul_sum,← Rat.cast_sum] at total
  exact total.trans_ne (mul_ne_zero nz ne)

end ArithmeticLine.Harmonic
