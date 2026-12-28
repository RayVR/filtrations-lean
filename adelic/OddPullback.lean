import CrossRatio

/-!
# Four fixed points of a rational map

Use the same binary forms and multiplicities as the four-point
pullback in the prime-counting argument. A degree k+s map with the
prescribed orders at 0, ∞, 1, u forces u to be algebraic. The
condition on square roots of -1 is unnecessary for this conclusion.
-/

noncomputable section
open Polynomial Finset OnePoint ParabolicBundle
open MvPolynomial (bind₁)

namespace ArithmeticLine.Harmonic

variable {F : Type} [Field F] {s k : ℕ} {u : F}

/-- The four multiplicity conditions without restrictions at other points. -/
def fourOrders (s k : ℕ) (u : F) (φ : RationalMap F) : Prop :=
  φ.degree = k+s ∧ k ≤ φ.multiplicity (0 : F) (0 : F) ∧ k ≤ φ.multiplicity ∞ ∞ ∧
  s+1 ≤ φ.multiplicity (1 : F) (1 : F) ∧ s+1 ≤ φ.multiplicity u u

/-- The public four-point theorem supplies the required map for u = -1. -/
theorem harmonic_map [CharZero F] (hs : Even s) (hk : Odd k) :
    ∃ φ : RationalMap F, fourOrders s k (-1) φ ∧
      ∀ I : F, I^2 = -1 → φ I = (I^(k+s) : F) := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨α,hα⟩ := hk
  have es : s = 2*i := by omega
  have ek : k = 2*α+1 := by omega
  have ed : k+s = 2*(α+i)+1 := by omega
  obtain ⟨φ,d,fix,val⟩ := RationalMap.exists_fixes_fourMarkedPoints F α i
  refine ⟨φ,⟨d.trans ed.symm,?_,?_,?_,?_⟩,by rw [ed]; exact val⟩
  · simpa [fourMarkedPoints_apply,harmonicNode,onAxes,ek] using fix (Option.some 0)
  · simpa [fourMarkedPoints_apply,onAxes,ek] using fix none
  · simpa [fourMarkedPoints_apply,harmonicNode,onAxes,es] using fix (Option.some 1)
  · simpa [fourMarkedPoints_apply,harmonicNode,onAxes,es] using fix (Option.some 2)

private def affine (G : F[X,Y]) : F[X] :=
  localExpansion (0 : F) G

private theorem affine_degree {G : F[X,Y]} {d : ℕ} (h : G.IsHomogeneous d) :
    (affine G).natDegree ≤ d :=
  (MvPolynomial.natDegree_onLine_le ..).trans h.totalDegree_le

private theorem reverse_coeff {G : F[X,Y]} {d j : ℕ}
    (h : G.IsHomogeneous d) (le : j ≤ d) :
    (localExpansion ∞ G).coeff j = (affine G).coeff (d-j) := by
  have eq : (affine G).homogenize d = G := homogenize_eq_of_isHomogeneous h (by simp [affine])
  calc _ = (localExpansion ∞ ((affine G).homogenize d)).coeff j := by rw [eq]
    _ = _ := by
      rw [homogenize,← Finset.Nat.sum_antidiagonal_swap,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [MvPolynomial.monomial_eq,Finsupp.prod_fintype,coeff_X_pow,le]

private theorem finite_expansion {G : F[X,Y]} {d : ℕ}
    (h : G.IsHomogeneous d) (b : F) :
    localExpansion b G = (affine G).comp (X+C b) := by
  have eq : (affine G).homogenize d = G := homogenize_eq_of_isHomogeneous h (by simp [affine])
  calc _ = localExpansion b ((affine G).homogenize d) := by rw [eq]
    _ = _ := by rw [localExpansion_coe, aeval_homogenize_of_eq_one (affine_degree h) _ rfl]; rfl

private theorem finite_order {φ : RationalMap F} {m : ℕ} {b : F}
    (h : m ≤ φ.multiplicity b b) :
    (X-C b)^m ∣ affine (φ.coord 0) - b • affine (φ.coord 1) := by
  have e : bind₁ φ.coord (localParameter b) = φ.coord 0 - b • φ.coord 1 := by
    simp [localParameter, MvPolynomial.C_mul']
  rw [RationalMap.le_multiplicity_iff,e,map_sub,_root_.map_smul,finite_expansion (φ.isHomogeneous 0),
    finite_expansion (φ.isHomogeneous 1)] at h
  rw [X_sub_C_pow_dvd_iff, sub_comp, smul_comp]
  exact h

private theorem infinite_order {φ : RationalMap F}
    (d : φ.degree = k+s) (h : k ≤ φ.multiplicity ∞ ∞) :
    (affine (φ.coord 1)).natDegree ≤ s := by
  have e : bind₁ φ.coord (localParameter ∞) = φ.coord 1 := by simp [localParameter]
  rw [RationalMap.le_multiplicity_iff,e,X_pow_dvd_iff] at h
  refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  by_cases le : j ≤ φ.degree
  · specialize h (φ.degree-j) (by omega)
    rw [reverse_coeff (φ.isHomogeneous 1) (by omega), Nat.sub_sub_self le] at h
    exact h
  exact coeff_eq_zero_of_natDegree_lt ((affine_degree (φ.isHomogeneous 1)).trans_lt (by omega))

private theorem affine_fibre {N D : F[X]} (sep : s < k)
    (le : N.natDegree ≤ k+s) (lo : D.natDegree ≤ s) (dv : X^k ∣ N) (b : F) :
    fibre s k (fun j => if j < k then -D.coeff j else N.coeff j) b = N - b • D := by
  ext j
  simp only [fibre,finsetSum_coeff,coeff_monomial,Finsupp.single_apply,Finset.sum_ite_eq',
    coeff_sub,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul]
  by_cases hj : j < k
  · have zn := X_pow_dvd_iff.mp dv j hj
    by_cases js : j ≤ s
    · have mem : j ∈ nodes s k := mem_union_left _ (mem_Icc.mpr ⟨by omega,js⟩)
      simp [hj,mem,zn,mul_comm]
    have zd := coeff_eq_zero_of_natDegree_lt (lo.trans_lt (not_le.mp js))
    simp [hj,zn,zd]
  have zd := coeff_eq_zero_of_natDegree_lt (lo.trans_lt (show s < j by omega))
  by_cases js : j ≤ k+s
  · have mem : j ∈ nodes s k := mem_union_right _ (mem_Icc.mpr ⟨by omega,js⟩)
    simp [hj,mem,zd]
  have zn := coeff_eq_zero_of_natDegree_lt (le.trans_lt (not_le.mp js))
  simp [hj,zn,zd]

/-- The affine numerator and denominator recover all the linear conditions.
The denominator has nonzero constant term. -/
theorem fourOrders.chart {φ : RationalMap F} (h : fourOrders s k u φ) (sep : s < k) :
    let N := localExpansion (0 : F) (φ.coord 0)
    let D := localExpansion (0 : F) (φ.coord 1)
    X^k ∣ N ∧ D.coeff 0 ≠ 0 ∧
      ramification s k (fun j => if j < k then -D.coeff j else N.coeff j) u := by
  obtain ⟨d,atZero,atInf,atOne,atU⟩ := h
  let N := affine (φ.coord 0)
  let D := affine (φ.coord 1)
  let c (j : ℕ) := if j < k then -D.coeff j else N.coeff j
  have le : N.natDegree ≤ k+s := d ▸ affine_degree (φ.isHomogeneous 0)
  have lo : D.natDegree ≤ s := infinite_order d atInf
  have dv : X^k ∣ N := by simpa using finite_order atZero
  have nz : D.coeff 0 ≠ 0 := by
    have zn := X_pow_dvd_iff.mp dv 0 (by omega)
    have apart := φ.valueAt_ne_zero (0 : F)
    rw [← coeff_zero_localExpansion,← coeff_zero_localExpansion] at apart
    exact apart.resolve_left (not_not.mpr zn)
  have ram : ramification s k c u := by
    unfold ramification c
    rw [affine_fibre sep le lo dv,affine_fibre sep le lo dv]
    exact ⟨by simpa using finite_order atOne,finite_order atU⟩
  exact ⟨dv,nz,ram⟩

/-- Evaluation in the chart, away from the poles. -/
theorem affine_value (φ : RationalMap F) (x : F)
    (ne : (localExpansion (0 : F) (φ.coord 1)).eval x ≠ 0) :
    φ x = (((localExpansion (0 : F) (φ.coord 0)).eval x /
      (localExpansion (0 : F) (φ.coord 1)).eval x : F) : OnePoint F) := by
  have e (i : Fin 2) :
      valueAt x (φ.coord i) = (localExpansion (0 : F) (φ.coord i)).eval x := by
    rw [← coeff_zero_localExpansion,finite_expansion (φ.isHomogeneous i),
      coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_C,zero_add]
    rfl
  change RationalMap.toFun φ _ = _
  rw [RationalMap.toFun,e,e,ite_eq_right ne]

/-- A fourth fixed mark of these orders cannot be transcendental. -/
theorem mark_algebraic (E : Type) [Field E] [CharZero E] [Algebra E F]
    {φ : RationalMap F} (h : fourOrders s k u φ)
    (sep : s < k) (hs : Even s) (hk : Odd k) (degree : 1 < k+s) :
    IsAlgebraic E u := by
  obtain ⟨_,nz,ram⟩ := h.chart sep
  apply ram.algebraic E sep hs hk degree
  exact ⟨0,mem_union_left _ (mem_Icc.mpr ⟨le_rfl,by omega⟩),
    by simp only [ite_eq_left (show 0 < k by omega),neg_ne_zero]; exact nz⟩

end ArithmeticLine.Harmonic
