import Mathlib.NumberTheory.Basic
import Mathlib.Data.Int.ModEq

/-!
# A first Frobenius test at the fourth mark

Keep 0, 1 and infinity fixed. For an odd prime p, all the marks
t = pi−1 reduce to −1. The standard lift T ↦ T^p sends them all
to −1 modulo p². Thus t−t^p remembers i modulo p.
-/
namespace JetGeometry

/-- The fourth coordinate, with the other three normalized to 0, 1 and infinity. -/
def fourth (p : ℕ) (i : ℤ) := (p:ℤ)*i - 1

theorem fourth_residue (p : ℕ) (i : ℤ) : fourth p i ≡ -1 [ZMOD p] := by
  symm
  simp [Int.modEq_iff_dvd,fourth]

/-- The ordinary Frobenius lift is constant on a residue class to order two. -/
theorem fourth_power {p : ℕ} (odd : Odd p) (i : ℤ) :
    (fourth p i)^p ≡ -1 [ZMOD (p:ℤ)^2] := by
  have h := dvd_sub_pow_of_dvd_sub (fourth_residue p i).symm.dvd 1
  symm
  simpa [Int.modEq_iff_dvd,odd.neg_one_pow] using h

/-- The first correction to the Frobenius lift separates the p choices
for the second digit. -/
theorem fourth_defect {p : ℕ} (odd : Odd p) (i : ℤ) :
    fourth p i - (fourth p i)^p ≡ (p:ℤ)*i [ZMOD (p:ℤ)^2] := by
  have h := (Int.ModEq.refl (fourth p i)).sub (fourth_power odd i)
  simpa [fourth] using h

theorem defect_iff {p : ℕ} (odd : Odd p) (i j : ℤ) :
    (fourth p i - (fourth p i)^p ≡ fourth p j - (fourth p j)^p [ZMOD (p:ℤ)^2]) ↔
      i ≡ j [ZMOD p] := by
  have nz : (p : ℤ) ≠ 0 := by obtain ⟨k,hk⟩ := odd; omega
  have eq : ((p:ℤ)*i ≡ (p:ℤ)*j [ZMOD (p:ℤ)^2]) ↔ i ≡ j [ZMOD p] := by
    rw [sq,Int.ModEq.mul_left_cancel_iff' nz]
  exact ⟨fun h => eq.mp ((fourth_defect odd i).symm.trans (h.trans (fourth_defect odd j))),
    fun h => (fourth_defect odd i).trans ((eq.mpr h).trans (fourth_defect odd j).symm)⟩

/-- Of the p lifts modulo p², precisely the harmonic lift is fixed. -/
theorem fixed_iff {p : ℕ} (odd : Odd p) (i : ℤ) :
    ((fourth p i)^p ≡ fourth p i [ZMOD (p:ℤ)^2]) ↔ (p:ℤ) ∣ i := by
  have h : ((fourth p i)^p ≡ fourth p i [ZMOD (p:ℤ)^2]) ↔
      (-1 ≡ fourth p i [ZMOD (p:ℤ)^2]) :=
    ⟨fun e => (fourth_power odd i).symm.trans e,fun e => (fourth_power odd i).trans e⟩
  have nz : (p : ℤ) ≠ 0 := by obtain ⟨k,hk⟩ := odd; omega
  rw [h,Int.modEq_iff_dvd,sq]
  simp [fourth,mul_dvd_mul_iff_left nz]

end JetGeometry
