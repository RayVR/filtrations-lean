import MixedContact

/-!
# The unique fourth section in mixed characteristic

Assume the residue field is K and the maximal ideal is generated
by p with square zero and annihilator (p). The fourth residue u
is fixed by Frobenius. For a nonzero Hasse invariant the contact
conditions determine both the lift of u and the entire affine map.
For a zero Hasse invariant there is no solution.
-/
noncomputable section
open Polynomial

namespace ArithmeticLine.Legendre

variable {R K : Type} [CommRing R] [Field K] {p n s : ℕ}

variable [CharP K p] {u : K}

/-- If there is a lift, it is unique as a pair of a marked section and
a polynomial on the finite chart. The choice of Q need not be unique. -/
theorem mixed_lift (eq : p = 2*s+1) (nz : u ≠ 0) (no : u ≠ 1) (fixed : u^p = u)
    (σ : R →+* K) (onto : Function.Surjective σ)
    (ker : ∀ x, (p:R)*x = 0 ↔ σ x = 0) (res : ∀ x, σ x = 0 → (p:R) ∣ x)
    (units : ∀ j : ℕ, 0 < j → j ≤ s → IsUnit (j:R)) :
    let solution (pair : R × R[X]) :=
      σ pair.1 = u ∧
      (pair.2.map σ = X^p ∧ pair.2.natDegree ≤ 3*s+1) ∧
      X^(s+1) ∣ pair.2 ∧ (X-1)^(s+1) ∣ pair.2-1 ∧
      (X-C pair.1)^(s+1) ∣ pair.2-C pair.1
    ((∃ pair, solution pair) ↔ hasse s u ≠ 0) ∧
      (hasse s u ≠ 0 → ∃! pair, solution pair) := by
  intro solution
  have necessary : (∃ pair, solution pair) → hasse s u ≠ 0 := by
    rintro ⟨⟨z,G⟩,lift,red,h⟩
    obtain ⟨Q,bound,e⟩ := (residue_correction eq σ ker res G).mp red
    subst G
    exact ((mixed_contacts eq nz no σ ker units lift Q bound).mp h).1
  suffices enough : hasse s u ≠ 0 → ∃! pair, solution pair from
    ⟨⟨necessary,fun ord => (enough ord).exists⟩,enough⟩
  intro ord
  obtain ⟨H,⟨bound,h0,h1,shape⟩,unique⟩ := ordinary_integral eq ord
  obtain ⟨Q,hQ⟩ := Polynomial.map_surjective σ onto H
  obtain ⟨a,ha⟩ := onto u
  let z := a^p + (p:R)*Q.eval a
  have lift : σ z = u := by
    simp only [z,map_add,map_pow,ha,fixed,map_mul,map_natCast,CharP.cast_eq_zero K p,
      zero_mul,add_zero]
  have b : (Q.map σ).natDegree ≤ 3*s+1 := by rw [hQ]; exact bound
  have val : z^p + (p:R)*Q.eval z = z :=
    section_independence σ ker res Q (lift.trans ha.symm)
  refine ⟨(z,X^p+C (p:R)*Q),⟨lift,(residue_correction eq σ ker res _).mpr ⟨Q,b,rfl⟩,?_⟩,?_⟩
  · apply (mixed_contacts eq nz no σ ker units lift Q b).mpr
    rw [hQ]
    exact ⟨ord,h0,h1,shape,val⟩
  rintro ⟨w,G⟩ ⟨hw,red,h⟩
  obtain ⟨J,bj,e⟩ := (residue_correction eq σ ker res G).mp red
  subst G
  obtain ⟨_,j0,j1,d,v⟩ := (mixed_contacts eq nz no σ ker units hw J bj).mp h
  have same : J.map σ = Q.map σ := (unique _ ⟨bj,j0,j1,d⟩).trans hQ.symm
  have point := section_eq σ ker res same (hw.trans lift.symm)
  exact Prod.ext (v.symm.trans (point.trans val)) (congrArg (X^p + ·) (correction_eq σ ker same))

end ArithmeticLine.Legendre
