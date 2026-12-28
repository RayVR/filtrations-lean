import Mathlib

/-!
# Inverse limits with a fixed degree bound

A compatible family of polynomials of bounded degree modulo pⁿ
has a unique polynomial over the p-adic integers as its limit.
-/
noncomputable section
open Polynomial PadicInt

namespace ArithmeticLine.Legendre.CoverLift

variable {p s n : ℕ} [Fact p.Prime] {a : ZMod p}

local notation "R" n:max => ZMod (p^(n+1))
local notation "Z" => ℤ_[p]
local notation "pr" i:max => (toZModPow (p := p) (i+1))
local notation "step" i:max =>
  (ZMod.castHom (pow_dvd_pow p (Nat.le_succ (i+1))) (ZMod (p^(i+1))))
local notation "red" i:max =>
  (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero i)) (ZMod p))

theorem residue_agrees (i : ℕ) :
    (red i).comp (pr i) = toZMod := by
  ext x
  let f := (red i).comp (pr i)
  have d := toZMod_spec x
  rw [maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at d
  have e := map_dvd f d
  rw [map_natCast,CharP.cast_eq_zero (ZMod p) p,zero_dvd_iff,map_sub,sub_eq_zero] at e
  change f x = _
  exact e.trans (by rw [ZMod.cast_eq_val,map_natCast,ZMod.natCast_zmod_val])

theorem all_levels {x y : Z} (same : ∀ i : ℕ, (pr i) x = (pr i) y) : x = y := by
  apply ext_of_toZModPow.mp
  rintro (_|i)
  · have sub : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact sub.elim _ _
  exact same i

theorem all_coefficients {P Q : Z[X]} (same : ∀ i : ℕ, P.map (pr i) = Q.map (pr i)) :
    P = Q := by
  ext1
  apply Finsupp.ext
  intro j
  apply all_levels
  intro i
  rw [← coeff_map,← coeff_map,same]

theorem lift_values (v : ∀ i : ℕ, R i) (agree : ∀ i : ℕ, (step i) (v (i+1)) = v i) :
    ∃ x : Z, ∀ i : ℕ, (pr i) x = v i := by
  let f : ℕ → ℤ := fun i => (v (i-1)).val
  have level (i : ℕ) : (f (i+1) : R i) = v i := by
    simp [f]
  have hi (i : ℕ) : (p:ℤ)^i ∣ f (i+1)-f i := by
    cases i with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ i =>
      rw [← Nat.cast_pow,← ZMod.intCast_eq_intCast_iff_dvd_sub,level i]
      have h := congrArg (step i) (level (i+1))
      rw [map_intCast,agree] at h
      exact h.symm
  refine ⟨ofIntSeq f (isCauSeq_padicNorm_of_pow_dvd_sub f p hi),fun i => ?_⟩
  exact (toZModPow_ofIntSeq_of_pow_dvd_sub f p hi (i+1)).trans (level i)

/-- One degree bound suffices over the entire tower. -/
theorem lift_polynomial (P : ∀ i : ℕ, (R i)[X])
    (agree : ∀ i : ℕ, (P (i+1)).map (step i) = P i) (size : ∀ i, (P i).natDegree ≤ n) :
    ∃ A : Z[X], A.natDegree ≤ n ∧ ∀ i, A.map (pr i) = P i := by
  have each (j : ℕ) := lift_values (fun i => (P i).coeff j)
    (fun i => by rw [← coeff_map,agree])
  choose v hv using each
  let A := ∑ j ∈ Finset.range (n+1), C (v j)*X^j
  have c (j : ℕ) : A.coeff j = if j ≤ n then v j else 0 := by
    simp [A]
  refine ⟨A,natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => by rw [c,ite_eq_right hj.not_ge]),?_⟩
  intro i
  ext j
  rw [coeff_map,c]
  split
  · exact hv j i
  next out => rw [map_zero,coeff_eq_zero_of_natDegree_lt ((size i).trans_lt (not_le.mp out))]

end ArithmeticLine.Legendre.CoverLift
