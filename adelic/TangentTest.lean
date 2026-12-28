import FourSections

/-!
# The Hasse invariant as a contact obstruction

Write p = 2s + 1. The prescribed order at each of the four
sections is s+1. Reducing the order at u to s gives a unique
tangent polynomial H for each displacement v. The extra order
is possible precisely when v times the Hasse coefficient vanishes.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {K : Type} [Field K] {p s : ℕ}

variable [Fact p.Prime] [CharP K p] {u : K}

local notation "D" => (X * (X-1) : K[X])

/-- Fit the first s coefficients at u. The remaining coefficient tests
the displacement v against the Legendre Hasse invariant. -/
theorem tangent_test (eq : p = 2*s+1) (nz : u ≠ 0) (no : u ≠ 1) (v : K) :
    ∃ H : K[X], (H.natDegree ≤ 3*s+1 ∧ X^(s+1) ∣ H ∧ (X-1)^(s+1) ∣ H ∧
      (X-C u)^s ∣ H-C v) ∧
    (∀ J : K[X], J.natDegree ≤ 3*s+1 → X^(s+1) ∣ J → (X-1)^(s+1) ∣ J →
      (X-C u)^s ∣ J-C v → J = H) ∧
    ((X-C u)^(s+1) ∣ H-C v ↔ v * hasse s u = 0) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have pos : 0 < s := by omega
  let d := (u*(u-1))^p
  have nd : d ≠ 0 := pow_ne_zero _ (mul_ne_zero nz (sub_ne_zero.mpr no))
  let f := C (v/d) * D^s
  obtain ⟨B,⟨small,div⟩,uniq⟩ := fit u f pos
  let H := D^(s+1) * B
  obtain ⟨deg,lo,hi⟩ := (three_sections pos H).mpr ⟨B,small,rfl⟩
  have lower := (fourth_contact eq nz no v B (show s ≤ p by omega)).mpr div
  refine ⟨H,⟨deg,lo,hi,lower⟩,?_,?_⟩
  · intro J bound h0 h1 hu
    obtain ⟨A,lt,rfl⟩ := (three_sections pos J).mp ⟨bound,h0,h1⟩
    have h := (fourth_contact eq nz no v A (show s ≤ p by omega)).mp hu
    rw [uniq A ⟨lt,h⟩]
  change (X-C u)^(s+1) ∣ D^(s+1) * B - C v ↔ _
  rw [fourth_contact eq nz no v B (show s+1 ≤ p by omega),last_contact small div,
    hasse_taylor eq]
  unfold f
  rw [taylor_mul,taylor_C,coeff_C_mul,div_mul_eq_mul_div,div_eq_zero_iff]
  simp [nd]

/-- The balanced infinitesimal contact equations have a solution if and
only if the displacement is zero or the Hasse invariant vanishes. -/
theorem tangent_iff (eq : p = 2*s+1) (nz : u ≠ 0) (no : u ≠ 1) (v : K) :
    (∃ H : K[X], H.natDegree ≤ 3*s+1 ∧ X^(s+1) ∣ H ∧ (X-1)^(s+1) ∣ H ∧
      (X-C u)^(s+1) ∣ H-C v) ↔ v * hasse s u = 0 := by
  obtain ⟨H,⟨bound,z,o,_⟩,unique,test⟩ := tangent_test eq nz no v
  constructor
  · rintro ⟨J,b,h0,h1,hu⟩
    have low := dvd_trans (pow_dvd_pow _ (Nat.le_succ s)) hu
    rw [unique J b h0 h1 low] at hu
    exact test.mp hu
  exact fun zero => ⟨H,bound,z,o,test.mpr zero⟩

end ArithmeticLine.Legendre
