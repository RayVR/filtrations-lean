import Ramification
import Lib.Polynomial.ProjectiveLine.FourNodes

/-!
# Solutions at the harmonic mark

Use the divided difference formula for the harmonic pullback.
Over any ring that contains the rationals the resulting coefficients
satisfy the two conditions. Their images in every residue field
are nonzero as a vector.
-/

noncomputable section
open Polynomial Finset ParabolicBundle

namespace ArithmeticLine.Harmonic

variable {s k : ℕ} {R A : Type} [CommRing R] [CommRing A]

theorem fibre_map (σ : R →+* A) (c : ℕ → R) (u : R) :
    (fibre s k c u).map σ = fibre s k (σ ∘ c) (σ u) := by
  rw [fibre,Polynomial.map_sum,fibre]
  refine sum_congr rfl fun j _ => ?_
  rw [Polynomial.map_monomial,Function.comp_apply]
  split <;> simp

theorem ramification.map {u : R} {c : ℕ → R} (h : ramification s k c u) (σ : R →+* A) :
    ramification s k (σ ∘ c) (σ u) := by
  constructor
  · simpa only [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one,
      fibre_map,map_one] using Polynomial.map_dvd σ h.1
  simpa only [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
    fibre_map] using Polynomial.map_dvd σ h.2

/-- The odd shifted exponents give a divided difference of order
s+1. Each of its coefficients at these exponents is nonzero. -/
theorem harmonic_solution (sep : s < k) (hs : Even s) (hk : Odd k) :
    ∃ c : ℕ → ℚ, ramification s k c (-1) ∧ c (k+s) ≠ 0 := by
  let S := nodes s k
  let G := S.filter (fun j => ¬ Even (shift k j))
  let m (j : G) : ℕ := j.val
  have inj : Function.Injective m := Subtype.val_injective
  have n : Fintype.card G = (s+1)+1 := by
    have h := card_filter_add_card_filter_not (s := S) (fun j => Even (shift k j))
    rw [even_card sep hs hk,show #S = _ from nodes_card sep] at h
    rw [Fintype.card_coe]
    unfold G
    omega
  let w : G → ℚ := Lagrange.nodalWeight univ (fun j => (m j : ℚ))
  let c (j : ℕ) := if h : j ∈ G then w ⟨j,h⟩ else 0
  have top : k+s ∈ G := by
    apply mem_filter.mpr
    refine ⟨mem_union_right _ (mem_Icc.mpr ⟨by omega,le_rfl⟩),?_⟩
    rw [shift,ite_eq_right (by omega),Nat.even_iff]
    rw [Nat.odd_iff] at hk
    rw [Nat.even_iff] at hs
    omega
  have coeff : c (k+s) ≠ 0 := by
    unfold c
    rw [dite_eq_left top]
    exact Lagrange.nodalWeight_ne_zero (Nat.cast_injective.comp inj).injOn (mem_univ _)
  have restrict (u : ℚ) : fibre s k c u =
      ∑ j : G, monomial (m j) (if m j < k then w j * u else w j) := by
    let b (j : ℕ) := monomial j (if j < k then c j * u else c j)
    have p : ∑ j ∈ G, b j = ∑ j ∈ S, b j :=
      sum_subset (filter_subset _ _) (fun j _ out => by simp [b,c,out])
    change ∑ j ∈ S, b j = _
    rw [← p,← sum_coe_sort]
    exact sum_congr rfl fun j _ => by simp [b,c,j.property,m]
  refine ⟨c,⟨?_,?_⟩,coeff⟩
  · have eq : fibre s k c 1 = ∑ j : G, w j • (X : ℚ[X]) ^ m j := by
      rw [restrict]
      simp [smul_eq_C_mul,C_mul_X_pow_eq_monomial]
    rw [eq]
    exact sub_one_pow_dvd_sum inj n _
  have eq : fibre s k c (-1) = -(∑ j : G, w j • (-X : ℚ[X]) ^ m j) := by
    rw [restrict,← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    have odd : Odd (shift k (m j)) := Nat.not_even_iff_odd.mp (mem_filter.mp j.2).2
    rw [smul_eq_C_mul,neg_eq_neg_one_mul (X : ℚ[X]),mul_pow]
    unfold shift at odd
    by_cases h : m j < k
    · rw [ite_eq_left h] at odd ⊢
      have e : Even (m j) := by rw [Nat.even_iff]; rw [Nat.odd_iff] at odd; omega
      simp [e.neg_one_pow,C_mul_X_pow_eq_monomial]
    rw [ite_eq_right h] at odd ⊢
    simp [odd.neg_one_pow,C_mul_X_pow_eq_monomial]
  have d : (X-C (-1 : ℚ)) ∣ (-X : ℚ[X])-1 := ⟨-1,by simp; ring⟩
  rw [eq]
  exact dvd_neg.mpr ((pow_dvd_pow_of_dvd d _).trans (sub_one_pow_dvd_sum inj n _))

end ArithmeticLine.Harmonic
