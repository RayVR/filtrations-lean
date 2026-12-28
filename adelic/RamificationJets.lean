import RamificationColumns

/-!
# The initial term of each jet after pullback

Input jet j in the i-th block first occurs at order m j + i.
The coefficient there is a unit. This fact uses the exact
multiplicity, with no assumption on the characteristic.
-/

noncomputable section
open Polynomial ParabolicBundle RankModule ValuedModule MetricLattice RealFiltration
open MvPolynomial (bind₁)
open scoped OnePoint NNReal RealInnerProductSpace

namespace JetGeometry

variable {K : Type} [Field K] {M : RankModule K} {e m : ℕ}
  {φ : RationalMap K} {s : OnePoint K}

private theorem jet_block (i : Fin m) (x : Fin e → M.Carrier) (k : ℕ)
    {u : K[X]} (factor : localExpansion s (bind₁ φ.coord (localParameter (φ s))) = X^m * u) :
    let v := localExpansion s (bind₁ φ.coord (localUnit (φ s)))
    moduleJet s ((mulMatrix (localParameter s ^ (i : ℕ) * localUnit s ^ (m-1-i))
        (φ.degree * (e-1) + 1) (φ.degree * (e-1) + 1 + (m-1)) *
        φ.substitutionMatrix e).onTuples x) k =
      ∑ j : Fin e, (X^(m * j + (i : ℕ)) * (u ^ (j : ℕ) * v ^ (e-1-j))).coeff k •
        moduleJet (φ s) x j := by
  intro v
  have homogeneous : (localParameter s ^ (i : ℕ) * localUnit s ^ (m-1-i)).IsHomogeneous (m-1) := by
    have h := ((isHomogeneous_localParameter s).pow (i : ℕ)).mul
      ((isHomogeneous_localUnit s).pow (m-1-i))
    rwa [one_mul,one_mul,Nat.add_sub_of_le (show (i : ℕ) ≤ m-1 by omega)] at h
  rw [moduleJet,← Matrix.onTuples_mul,← Matrix.mul_assoc,jetRow,formRows_mul_mulMatrix _
    homogeneous rfl,RationalMap.substitutionMatrix,formRows_mul_formMatrix _ φ.isSection_bind₁,
    formRows_eq_sum (φ s)]
  simp only [map_sum,LinearMap.map_smul,LinearMap.sum_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  change ((localExpansion s (localParameter s ^ (i : ℕ) * localUnit s ^ (m-1-i) *
    (bind₁ φ.coord (localParameter (φ s) ^ (j : ℕ) *
    localUnit (φ s) ^ (e-1-j))))).coeff k) • moduleJet (φ s) x j = _
  simp only [map_mul,map_pow,localExpansion_localParameter,localExpansion_localUnit,one_pow,
    mul_one,factor,v,pow_add,pow_mul,mul_pow]
  rw [show X ^ (i : ℕ) * ((X ^ m) ^ (j : ℕ) * u ^ (j : ℕ) * v ^ (e-1-j)) =
    ((X ^ m) ^ (j : ℕ) * X ^ (i : ℕ)) * (u ^ (j : ℕ) * v ^ (e-1-j)) by ring]

/-- The expansion orders form m disjoint arithmetic progressions.
Their union is the full set of input coordinates in increasing order. -/
theorem ramified_jets (exactOrder : φ.multiplicity s (φ s) = m)
    (x : (Σ _ : Fin m, Fin e) → M.Carrier) :
    ∃ w : (Σ _ : Fin m, Fin e) → K[X], (∀ p, (w p).coeff 0 ≠ 0) ∧
      ∀ k, moduleJet s ((ramifiedMatrix φ s m e).onTuples x) k =
        ∑ p : Σ _ : Fin m, Fin e, (X^(m * p.2 + (p.1 : ℕ)) * w p).coeff k •
          moduleJet (φ s) (fun j => x ⟨p.1,j⟩) p.2 := by
  obtain ⟨u,good,factor⟩ := ramification_unit exactOrder
  let v := localExpansion s (bind₁ φ.coord (localUnit (φ s)))
  refine ⟨fun p => u ^ (p.2 : ℕ) * v ^ (e-1-p.2),fun p => ?_,fun k => ?_⟩
  · have nv : v.coeff 0 ≠ 0 := unit_on_pullback φ s
    simp only [coeff_zero_eq_eval_zero,eval_mul,eval_pow]
    exact mul_ne_zero (pow_ne_zero _ (by rwa [← coeff_zero_eq_eval_zero]))
      (pow_ne_zero _ (by rwa [← coeff_zero_eq_eval_zero]))
  rw [ramified_apply,Fintype.sum_sigma]
  simp only [moduleJet,map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => jet_block i (fun j => x ⟨i,j⟩) k factor)

end JetGeometry
