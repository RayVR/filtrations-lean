import DividedContact
import DividedShape

/-!
# Contact over a ring of length two

The special fibre of the fourth section is u. The three finite
contact conditions determine the divided derivative. The degree
bound on the correction expresses the order at infinity.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {R K : Type} [CommRing R] [Field K] {p n s : ℕ}

variable [CharP K p] {u : K}

local notation "F" u:max => (X * (X-1) * (X-C u))

/-- Test the three actual polynomial divisibilities by one normalized
differential equation over the residue field and a fixed value upstairs. -/
theorem mixed_contacts (eq : p = 2*s+1) (nz : u ≠ 0) (no : u ≠ 1)
    (σ : R →+* K) (ker : ∀ x, (p:R)*x = 0 ↔ σ x = 0)
    (units : ∀ j : ℕ, 0 < j → j ≤ s → IsUnit (j:R))
    {z : R} (lift : σ z = u) (Q : R[X]) (bound : (Q.map σ).natDegree ≤ 3*s+1) :
    let G := X^p + C (p:R)*Q
    let H := Q.map σ
    (X^(s+1) ∣ G ∧ (X-1)^(s+1) ∣ G-1 ∧ (X-C z)^(s+1) ∣ G-C z) ↔
      hasse s u ≠ 0 ∧ H.eval 0 = 0 ∧ H.eval 1 = 0 ∧
      X^(p-1) + derivative H = C (hasse s u)⁻¹ * (F u)^s ∧ z^p + (p:R)*Q.eval z = z := by
  intro G H
  have pn : p ≠ 0 := by omega
  have zero := divided_contact σ ker units Q 0 0
  have one := divided_contact σ ker units Q 1 1
  have other := divided_contact σ ker units Q z z
  simp only [map_zero,sub_zero,zero_pow pn,zero_add,ker,← eval₂_at_apply,← eval_map] at zero
  simp only [map_one,one_pow,add_eq_left,ker,← eval₂_at_apply,← eval_map] at one
  rw [lift] at other
  unfold G H
  rw [zero,one,other]
  have link := divided_shape eq nz no bound
  constructor
  · rintro ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩
    obtain ⟨ord,shape⟩ := link.mp ⟨b,d,f⟩
    exact ⟨ord,a,c,shape,e⟩
  rintro ⟨ord,a,c,shape,e⟩
  obtain ⟨b,d,f⟩ := link.mpr ⟨ord,shape⟩
  exact ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩

/-- The value of a map of the form X^p+pQ depends only on the residue
of its argument and of the correction. -/
theorem section_eq (σ : R →+* K) (ker : ∀ x, (p:R)*x = 0 ↔ σ x = 0)
    (res : ∀ x, σ x = 0 → (p:R) ∣ x)
    {Q J : R[X]} (equal : Q.map σ = J.map σ) {z w : R} (same : σ z = σ w) :
    z^p + (p:R)*Q.eval z = w^p + (p:R)*J.eval w := by
  rw [section_independence σ ker res Q same,add_right_inj,← sub_eq_zero,← mul_sub,ker,
    map_sub,← eval₂_at_apply,← eval₂_at_apply,← eval_map,← eval_map,equal,sub_self]

omit [CharP K p] in
/-- The polynomial on the affine chart is independent of the chosen
lift of the correction coefficients. -/
theorem correction_eq (σ : R →+* K) (ker : ∀ x, (p:R)*x = 0 ↔ σ x = 0)
    {Q J : R[X]} (equal : Q.map σ = J.map σ) : C (p:R)*Q = C (p:R)*J := by
  ext j
  rw [coeff_C_mul,coeff_C_mul,← sub_eq_zero,← mul_sub,ker,map_sub,
    ← coeff_map,← coeff_map,equal,sub_self]

/-- The reduction and the actual degree on the finite chart characterize
the admissible corrections. -/
theorem residue_correction (eq : p = 2*s+1) (σ : R →+* K)
    (ker : ∀ x, (p:R)*x = 0 ↔ σ x = 0) (res : ∀ x, σ x = 0 → (p:R) ∣ x)
    (G : R[X]) :
    (G.map σ = X^p ∧ G.natDegree ≤ 3*s+1) ↔
      ∃ Q : R[X], (Q.map σ).natDegree ≤ 3*s+1 ∧ G = X^p + C (p:R)*Q := by
  have small : (X^p:R[X]).natDegree ≤ 3*s+1 := (natDegree_X_pow_le p).trans (by omega)
  have scale (Q : R[X]) : (C (p:R)*Q).natDegree ≤ 3*s+1 ↔ (Q.map σ).natDegree ≤ 3*s+1 := by
    simp only [natDegree_le_iff_coeff_eq_zero,coeff_C_mul,ker,coeff_map]
  constructor
  · rintro ⟨red,deg⟩
    have d : C (p:R) ∣ G-X^p := by
      rw [C_dvd_iff_dvd_coeff]
      intro i
      apply res
      rw [← coeff_map,Polynomial.map_sub,red,Polynomial.map_pow,Polynomial.map_X,sub_self,coeff_zero]
    obtain ⟨Q,e⟩ := d
    refine ⟨Q,(scale Q).mp ?_,sub_eq_iff_eq_add'.mp e⟩
    rw [← e]
    exact (natDegree_sub_le _ _).trans (max_le deg small)
  rintro ⟨Q,b,rfl⟩
  refine ⟨?_,(natDegree_add_le _ _).trans (max_le small ((scale Q).mpr b))⟩
  simp

end ArithmeticLine.Legendre
