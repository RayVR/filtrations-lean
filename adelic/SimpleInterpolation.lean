import Lib.Polynomial.ProjectiveLine.RationalMap
import Mathlib.LinearAlgebra.Lagrange

/-!
# Interpolation with simple fixed points

At the old points require a fixed value and derivative one.
At the new points prescribe arbitrary values. A correction by
a multiple of the square of the old node polynomial has both
properties.
-/

noncomputable section
open Polynomial ParabolicBundle OnePoint

namespace JetGeometry

variable {F J : Type} [Field F] [Fintype J]

private theorem at_most_one {r : ℕ∞} (le : 1 ≤ r) (no : ¬ ((2 : ℕ) : ℕ∞) ≤ r) :
    r = 1 := by
  cases r using ENat.recTopCoe with
  | top => exact (no le_top).elim
  | coe n =>
    rw [ENat.natCast_le_natCast] at no
    rw [← Nat.cast_one,ENat.natCast_le_natCast] at le
    rw [show n = 1 by omega,Nat.cast_one]

/-- An arbitrary finite list of new values is compatible with
simple fixed points on the whole old set. -/
theorem simple_interpolation (T : Finset F) {a b : F} (ha : a ∈ T) (hb : b ∈ T)
    (ne : a ≠ b) (v : J ↪ F) (fresh : ∀ j, v j ∉ T) (w : J → F) :
    ∃ φ : RationalMap F, φ.degree ≤ 2 * T.card + Fintype.card J + 1 ∧
      (∀ t ∈ T, φ t = t ∧ φ.multiplicity t t = 1) ∧
      ∀ j, φ (v j) = w j := by
  classical
  let B : F[X] := ∏ c ∈ T, (X - C c)
  have root (t : F) : B.eval t = 0 ↔ t ∈ T := by
    simp [B,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero]
  let r := fun j => (w j - v j)/(B.eval (v j))^2
  let R := Lagrange.interpolate Finset.univ v r
  let P := X + B^2 * R
  have fixed (t) (ht : t ∈ T) : P.eval t = t := by simp [P,(root t).mpr ht]
  have pos : 0 < P.natDegree := by
    by_contra! low
    have eq (t) (ht : t ∈ T) : t = P.coeff 0 := by
      have h := fixed t ht
      rwa [eq_C_of_natDegree_le_zero low,eval_C,eq_comm] at h
    exact ne ((eq a ha).trans (eq b hb).symm)
  have cop (c : F) : P.eval c ≠ 0 ∨ (1 : F[X]).eval c ≠ 0 := by simp
  obtain ⟨φ,degree,_,val,order⟩ :=
    RationalMap.exists_of_eval_ne_zero cop (m := 1) one_pos (by simpa)
  refine ⟨φ,?_,fun t ht => ?_,fun j => ?_⟩
  · have rle : R.natDegree ≤ Fintype.card J := by
      have lt := Lagrange.degree_interpolate_lt r v.injective.injOn (s := Finset.univ)
      exact natDegree_le_of_degree_le (by simpa only [Finset.card_univ] using lt.le)
    rw [degree]
    refine natDegree_add_le _ _ |>.trans (max_le (by simp) (natDegree_mul_le.trans ?_))
    have d : B.natDegree = T.card := by simp [B]
    rw [natDegree_pow,d]
    omega
  · have same : φ t = t := (val t t).mpr (by simpa using fixed t ht)
    refine ⟨same,at_most_one (RationalMap.apply_eq_iff_one_le_multiplicity.mp same) ?_⟩
    intro twice
    have linear : (X - C t)^2 ∣ X - C t := by
      have first := (order t t 2).mp twice
      have second : (X - C t)^2 ∣ B^2 * R :=
        (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr ((root t).mpr ht)) 2).mul_right _
      convert dvd_sub first second using 1
      unfold P
      rw [smul_eq_C_mul]
      ring
    have bad := natDegree_le_of_dvd linear (X_sub_C_ne_zero t)
    simp [natDegree_pow] at bad
  have nz : B.eval (v j) ≠ 0 := mt ((root _).mp) (fresh j)
  have hj : R.eval (v j) = r j :=
    Lagrange.eval_interpolate_at_node r v.injective.injOn (Finset.mem_univ j)
  apply (val _ _).mpr
  rw [show P = X + B^2 * R from rfl,eval_add,eval_X,eval_mul,eval_pow,hj,
    eval_one,mul_one]
  unfold r
  rw [mul_div_cancel₀ _ (pow_ne_zero _ nz)]
  ring

end JetGeometry
