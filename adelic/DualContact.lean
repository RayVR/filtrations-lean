import NilContact

/-!
# Frobenius contact over dual numbers

The displacement of the source vanishes under Frobenius.
The target displacement remains in the contact equation.
-/
noncomputable section
open Polynomial TrivSqZeroExt DualNumber

namespace ArithmeticLine.Legendre

variable {K : Type} [Field K] {p n s : ℕ}
local notation "ι" => algebraMap K (DualNumber K)
local notation "π" => AlgHom.toRingHom (TrivSqZeroExt.fstHom K K K)
local notation "E" => C (ε : DualNumber K)

private theorem eps_zero (x : K[ε]) : ε * x = 0 ↔ π x = 0 := by
  change ε * x = 0 ↔ x.fst = 0
  constructor
  · intro h
    simpa using congrArg TrivSqZeroExt.snd h
  intro h
  exact TrivSqZeroExt.ext (by simp) (by simp [h])

/-- The numerator and denominator over the dual numbers satisfy the
prescribed contact exactly when their corrections do over the field. -/
theorem dual_contact [Fact p.Prime] [CharP K p] (le : n ≤ p)
    (z : K[ε]) (v : K) (A B : K[X]) :
    (X-C z)^n ∣ X^p + E * A.map ι - C (z^p + ε*ι v) * (1 - E * B.map ι) ↔
    (X-C z.fst)^n ∣ A + X^p * B - C v := by
  have : CharP (DualNumber K) p := charP_of_injective_ringHom (RingHom.injective ι) p
  have split : RingHom.comp π ι = RingHom.id K := by ext x; rfl
  have h := nil_fraction_contact le π eps_zero eps_pow_two z (ι v) (A.map ι) (B.map ι)
  rw [map_map,map_map,split,Polynomial.map_id,Polynomial.map_id] at h
  exact h

/-- Frobenius is constant on the dual infinitesimal neighbourhood. -/
theorem dual_power [Fact p.Prime] [CharP K p] (u w : K) :
    (ι u + ε * ι w)^p = ι (u^p) := by
  have : CharP (DualNumber K) p := charP_of_injective_ringHom (RingHom.injective ι) p
  have e : (ε : K[ε])^p = 0 :=
    pow_eq_zero_of_le (Fact.out : p.Prime).two_le eps_pow_two
  rw [add_pow_char _ _ p,mul_pow,e,zero_mul,add_zero,map_pow]

end ArithmeticLine.Legendre
