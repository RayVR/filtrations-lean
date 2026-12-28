import Ramification

/-!
# The first coefficient of a harmonic pullback

For a map with numerator N, denominator D and orders k,k,s+1,s+1,
the first coefficient at zero is N_k/D_0. Two moments compute
it as a ratio of products of differences of integer nodes.
-/
noncomputable section
open Finset Polynomial

namespace ArithmeticLine.Harmonic

variable {F : Type} [Field F] {s k t l q : ℕ}

/-- The exponents in the odd part of the two contact equations. -/
def oddNodes (s k : ℕ) :=
  (nodes s k).filter fun j => ¬ Even (shift k j)

/-- Denominator of the Lagrange weight at j in the odd part. -/
def nodeFactor (s k j : ℕ) : ℤ := value ℤ ((oddNodes s k).erase j) j

theorem zero_node (sep : s < k) : 0 ∈ oddNodes s k := by
  simp [oddNodes,nodes,shift,show 0 < k by omega]

theorem first_node (s : ℕ) (hk : Odd k) : k ∈ oddNodes s k := by
  simp [oddNodes,nodes,shift,hk]

theorem last_node (hs : Even s) (hk : Odd k) : k+s ∈ oddNodes s k := by
  simp [oddNodes,nodes,shift,hk.add_even hs]

theorem factor_ne (s k j : ℕ) : nodeFactor s k j ≠ 0 := value_ne (notMem_erase _ _)

variable [CharZero F]

private theorem odd_moments {c : ℕ → F} (h : ramification s k c (-1)) :
    moments (oddNodes s k) s c := by
  have base : moments (nodes s k) s c := by
    have one : (X-C (1 : F))^(s+1) ∣ fibre s k c 1 := by simpa using h.1
    simpa only [one_pow,mul_one] using fibre_moments one
  have twist := fibre_moments h.2
  intro T le
  apply mul_left_cancel₀ (by norm_num : (2:F) ≠ 0)
  rw [mul_zero,oddNodes,sum_filter,Finset.mul_sum]
  have eq := congrArg₂ (· - ·) (base T le) (twist T le)
  rw [← sum_sub_distrib,sub_self] at eq
  refine (sum_congr rfl ?_).trans eq
  intro j _
  by_cases par : Even (shift k j)
  · simp [par,par.neg_one_pow]
  simp only [ite_eq_left par,(Nat.not_even_iff_odd.mp par).neg_one_pow]
  ring

/-- The ratio is independent of the choice of the two binary forms. -/
theorem harmonic_coefficient (sep : s < k) (hs : Even s) (hk : Odd k)
    {N D : F[X]} (den : D.coeff 0 ≠ 0)
    (ram : ramification s k (fun j => if j < k then -D.coeff j else N.coeff j) (-1)) :
    N.coeff k / D.coeff 0 = -(nodeFactor s k 0 : F) / nodeFactor s k k := by
  have size : #(oddNodes s k) = s+2 := by
    have h := card_filter_add_card_filter_not (s := nodes s k) (fun j => Even (shift k j))
    rw [even_card sep hs hk,nodes_card sep] at h
    unfold oddNodes
    omega
  have eq := proportional size (odd_moments ram) (first_node s hk) (zero_node sep)
  have value_eq (j : ℕ) : (nodeFactor s k j : F) = value F ((oddNodes s k).erase j) j :=
    value_map (Int.castRingHom F) _ _
  rw [div_eq_div_iff den (Int.cast_ne_zero.mpr (factor_ne _ _ _)),value_eq,value_eq]
  simp only [lt_self_iff_false,ite_false,ite_eq_left (show 0 < k by omega)] at eq
  rw [eq]
  ring

end ArithmeticLine.Harmonic
