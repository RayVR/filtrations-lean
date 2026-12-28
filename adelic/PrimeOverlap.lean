import CoprimeChoices

/-!
# One prime sees at most one factor

The exponent of the prime is unrestricted. The bound
depends only on the largest factor in the product.
-/

noncomputable section
open Filter Topology Finset
namespace JetGeometry

theorem prime_overlap {s : Finset ℕ} {f : ℕ → ℕ} {b : ℝ} (hb : 0 ≤ b)
    (pos : ∀ i ∈ s, 0 < f i) (size : ∀ i ∈ s, Real.log (f i) ≤ b)
    (cop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (f i).Coprime (f j))
    {p : ℕ} (hp : p.Prime) (d : ℕ) :
    Real.log (Nat.gcd (p^d) (∏ i ∈ s, f i)) ≤ b := by
  by_cases divides : ∃ i ∈ s, p ∣ f i
  · obtain ⟨i,hi,dv⟩ := divides
    have free : p.Coprime (∏ j ∈ s.erase i, f j) := by
      refine Nat.coprime_prod_right_iff.mpr fun j hj => ?_
      obtain ⟨ne,mem⟩ := mem_erase.mp hj
      exact (cop i hi j mem ne.symm).of_dvd_left dv
    rw [← prod_erase_mul s f hi,(free.pow_left d).symm.gcd_mul_left_cancel_right]
    have gp := Nat.gcd_pos_of_pos_left (f i) (pow_pos hp.pos d)
    refine le_trans (Real.log_le_log (by positivity) ?_) (size i hi)
    exact_mod_cast (Nat.le_of_dvd (pos i hi) (Nat.gcd_dvd_right (p^d) (f i)))
  have free : p.Coprime (∏ j ∈ s, f j) :=
    Nat.coprime_prod_right_iff.mpr fun i hi =>
      hp.coprime_iff_not_dvd.mpr (fun h => divides ⟨i,hi,h⟩)
  simpa only [(free.pow_left d).gcd_eq_one,Nat.cast_one,Real.log_one] using hb

end JetGeometry
