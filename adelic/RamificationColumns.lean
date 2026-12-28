import New.Foundations.Sections.LocalDegree

/-!
# Sections for the reverse pullback inequality

At a point of multiplicity m use m sections, one for each
residue class of the jet order modulo m. Multiply the i-th
pullback by the i-th power of the local parameter. Powers of
the local unit give the products the same degree.
-/

noncomputable section
open Polynomial ParabolicBundle RankModule ValuedModule MetricLattice RealFiltration
open MvPolynomial (bind₁)
open scoped OnePoint NNReal RealInnerProductSpace

namespace JetGeometry

variable {K : Type} [Field K] {M : RankModule K} {e m : ℕ}
  {φ : RationalMap K} {s : OnePoint K}

/-- After division by the exact power of the local parameter,
the first coefficient is nonzero. -/
theorem ramification_unit (exactOrder : φ.multiplicity s (φ s) = m) :
    ∃ u : K[X], u.coeff 0 ≠ 0 ∧
      localExpansion s (bind₁ φ.coord (localParameter (φ s))) = X^m * u := by
  obtain ⟨u,eq⟩ := RationalMap.le_multiplicity_iff.mp exactOrder.ge
  refine ⟨u,fun zero => ?_,eq⟩
  have more : ((m+1 : ℕ) : ℕ∞) ≤ φ.multiplicity s (φ s) := by
    rw [RationalMap.le_multiplicity_iff,eq,pow_succ]
    exact mul_dvd_mul_left _ (X_dvd_iff.mpr zero)
  rw [exactOrder,ENat.natCast_le_natCast] at more
  omega

/-- The pullback of the local unit at the image is a unit at the point. -/
theorem unit_on_pullback (φ : RationalMap K) (s : OnePoint K) :
    (localExpansion s (bind₁ φ.coord (localUnit (φ s)))).coeff 0 ≠ 0 := by
  obtain ⟨c,ne,val⟩ := φ.exists_valueAt_bind₁ s
  rw [coeff_zero_localExpansion,val (isHomogeneous_localUnit (φ s)),valueAt_localUnit,pow_one,
    mul_one]
  exact ne

/-- The matrix of the sum of the m weighted pullbacks. The
columns are grouped by the residue of their initial jet. -/
def ramifiedMatrix (φ : RationalMap K) (s : OnePoint K) (m e : ℕ) :
    Matrix (Fin (φ.degree * (e-1) + 1 + (m-1))) (Σ _ : Fin m, Fin e) K :=
  Matrix.of fun l p =>
    (mulMatrix (localParameter s ^ (p.1 : ℕ) * localUnit s ^ (m-1-p.1))
      (φ.degree * (e-1) + 1) (φ.degree * (e-1) + 1 + (m-1)) * φ.substitutionMatrix e) l p.2

/-- Action on the individual sections, prior to addition. -/
theorem ramified_apply (φ : RationalMap K) (s : OnePoint K)
    (x : (Σ _ : Fin m, Fin e) → M.Carrier) :
    (ramifiedMatrix φ s m e).onTuples x =
      ∑ i : Fin m, (mulMatrix (localParameter s ^ (i : ℕ) * localUnit s ^ (m-1-i))
        (φ.degree * (e-1) + 1) (φ.degree * (e-1) + 1 + (m-1)) *
        φ.substitutionMatrix e).onTuples (fun j => x ⟨i,j⟩) := by
  rw [Matrix.onTuples_eq_sum_onTuples_submatrix (Equiv.refl (Σ _ : Fin m, Fin e))]
  rfl

variable [Infinite K]

private theorem multiply_parameter (x : Subbundle M) (s : OnePoint K) (n : ℕ)
    {l : ℕ} (len : e + n = l) (v : Fin e → M.Carrier) (hv : v ∈ x.sections e) :
    (mulMatrix (localParameter s ^ n) e l).onTuples v ∈ x.sections l := by
  subst l
  induction n with
  | zero => simpa [mulMatrix_one]
  | succ n ih =>
    rw [pow_succ',← mulMatrix_mul_mulMatrix ((isHomogeneous_localParameter s).pow n),
      Matrix.onTuples_mul,one_mul]
    exact Sub.mem_comap.mp (show _ ∈ (x.sections (e + n + 1)).comap
      (mulLocalParameter s (e + n)) from (x.isSaturatedAt_sections s (e+n)).symm ▸ ih)

private theorem multiply_unit (x : Subbundle M) (s : OnePoint K) (n : ℕ)
    (v : Fin e → M.Carrier) (hv : v ∈ x.sections e) :
    (mulMatrix (localUnit s ^ n) e (e+n)).onTuples v ∈ x.sections (e+n) := by
  obtain ⟨t,eq⟩ : ∃ t : OnePoint K, localUnit s = localParameter t := by
    cases s with
    | infty => exact ⟨(0 : K),by simp [localUnit,localParameter]⟩
    | coe _ => exact ⟨∞,rfl⟩
  rw [eq]
  exact multiply_parameter x t n rfl v hv

/-- Every column block maps sections into the pulled subbundle. -/
theorem ramified_sections (φ : RationalMap K) (s : OnePoint K)
    (x : Subbundle M) (m e : ℕ) :
    (Sub.pi (Equiv.refl (Σ _ : Fin m, Fin e)) (fun _ => x.sections e)).map
      (ramifiedMatrix φ s m e) ≤ (Subbundle.pullback φ x).sections _ := by
  refine Sub.map_le_iff_forall_onTuples_mem.mpr fun v hv => ?_
  rw [ramified_apply]
  refine sum_mem fun i _ => ?_
  have pulled := Sub.map_le_iff_forall_onTuples_mem.mp
    (Subbundle.map_substitutionMatrix_sections_le e x φ) _ (Sub.mem_pi.mp hv i)
  rw [Matrix.onTuples_mul,← mulMatrix_mul_mulMatrix ((isHomogeneous_localUnit s).pow (m-1-i)),
    Matrix.onTuples_mul,one_mul]
  exact multiply_parameter _ s i (by omega) _ (multiply_unit _ s _ _ pulled)

end JetGeometry
