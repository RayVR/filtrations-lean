import HarmonicCoefficient

/-!
# The prime in the first coefficient

All node differences for a map of smaller degree are units at q.
At degree q and positive second order parameter, only the pair
of endpoints has difference divisible by q. It contributes once.
-/
noncomputable section
open Finset Polynomial

namespace ArithmeticLine.Harmonic

variable {F : Type} [Field F] {s k t l q : ℕ}

private theorem node_le {j : ℕ} (h : j ∈ oddNodes s k) : j ≤ k+s := by
  have mem := (mem_filter.mp h).1
  simp only [nodes,mem_union,mem_Icc] at mem
  omega

variable [Fact q.Prime]

theorem small_factor (small : k+s < q) {j : ℕ} (le : j ≤ k+s) :
    (nodeFactor s k j : ZMod q) ≠ 0 := by
  change Int.castRingHom (ZMod q) (value ℤ _ _) ≠ 0
  rw [value_map]
  apply prod_ne_zero_iff.mpr
  intro i hi
  obtain ⟨ne,mem⟩ := mem_erase.mp hi
  apply sub_ne_zero.mpr
  intro e
  exact ne (CharP.natCast_injOn_Iio (ZMod q) q ((node_le mem).trans_lt small)
    (le.trans_lt small) e.symm)

theorem first_factor (degree : k+s = q) (pos : 0 < s) (sep : s < k) :
    (nodeFactor s k k : ZMod q) ≠ 0 := by
  change Int.castRingHom (ZMod q) (value ℤ _ _) ≠ 0
  rw [value_map]
  apply prod_ne_zero_iff.mpr
  intro i hi
  obtain ⟨ne,mem⟩ := mem_erase.mp hi
  apply sub_ne_zero.mpr
  intro e
  rcases ((node_le mem).trans_eq degree).eq_or_lt with same|lt
  · rw [same,CharP.cast_eq_zero (ZMod q) q,CharP.cast_eq_zero_iff (ZMod q) q] at e
    exact (Nat.le_of_dvd (by omega) e).not_gt (by omega)
  exact ne (CharP.natCast_injOn_Iio (ZMod q) q lt (by show k < q; omega) e.symm)

/-- The factor at zero is q times an integer which is nonzero modulo q. -/
theorem zero_factor (degree : k+s = q) (hs : Even s) (hk : Odd k) :
    ∃ a : ℤ, nodeFactor s k 0 = (q:ℤ)*a ∧ (a : ZMod q) ≠ 0 := by
  let S := (oddNodes s k).erase 0
  have hq : q ∈ S := mem_erase.mpr ⟨(Fact.out : q.Prime).ne_zero,
    degree ▸ last_node hs hk⟩
  refine ⟨-value ℤ (S.erase q) 0,?_,?_⟩
  · change value ℤ S 0 = _
    unfold value
    rw [← prod_erase_mul _ _ hq]
    push_cast
    ring
  rw [Int.cast_neg,neg_ne_zero]
  change Int.castRingHom (ZMod q) _ ≠ 0
  rw [value_map]
  apply prod_ne_zero_iff.mpr
  intro i hi
  obtain ⟨neq,mem⟩ := mem_erase.mp hi
  obtain ⟨nz,inside⟩ := mem_erase.mp mem
  have lt := lt_of_le_of_ne ((node_le inside).trans_eq degree) neq
  rw [Nat.cast_zero,zero_sub,neg_ne_zero,ne_eq,CharP.cast_eq_zero_iff (ZMod q) q]
  exact fun d => lt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) d)

end ArithmeticLine.Harmonic
