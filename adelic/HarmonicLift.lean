import NodalWeights

/-!
# Local rigidity at the harmonic cross-ratio

A solution of the two ramification systems over a commutative ring
specializes at the mark -1 to a nonzero coefficient vector.
In residue characteristic zero the mark is then -1 on a whole
neighbourhood. This also rules out a first-order deformation.
-/

noncomputable section
open Finset

namespace ArithmeticLine.Harmonic

variable {R : Type} [CommRing R]
variable {c : ℕ → R} {s k : ℕ} {u : R}

section
variable {K : Type} [CommRing K]

theorem value_map (σ : R →+* K) (T : Finset ℕ) (j : ℕ) :
    σ (value R T j) = value K T j := by simp [value]

theorem moments.map {S : Finset ℕ} (h : moments S s c) (σ : R →+* K) :
    moments S s (σ ∘ c) := by
  intro T le
  simpa only [map_sum,map_mul,value_map,Function.comp_apply,map_zero] using
    congrArg σ (h T le)

/-- At an odd power the divided difference at -1 is the exponent. -/
private theorem divided (σ : R →+* K) (hu : σ u = -1) {m : ℕ} (odd : Odd m) :
    σ (∑ l ∈ range m, u^l * (-1)^(m-1-l)) = m := by
  simp only [map_sum,map_mul,map_pow,hu,map_neg,map_one,geom_sum₂_self]
  have even : Even (m-1) := by
    rw [Nat.even_iff]
    rw [Nat.odd_iff] at odd
    omega
  rw [even.neg_one_pow,mul_one]

end

variable {K : Type} [Field K]

/-- The obstruction is an exact product identity. The coefficient
of u+1 stays nonzero under specialization. No topology on R is needed. -/
theorem rigidity_of_moment (sep : s < k) (hs : Even s) (hk : Odd k)
    (σ : R →+* K) (hu : σ u = -1)
    (base : moments (nodes s k) s c)
    (other : moments (nodes s k) s (fun j => c j * u^shift k j))
    (key : let T := (nodes s k).filter (fun j => Even (shift k j))
      ∑ j ∈ nodes s k, σ (c j) * (shift k j : K) * value K T j ≠ 0) :
    ∃ b : R, σ b ≠ 0 ∧ b*(u+1) = 0 := by
  let S := nodes s k
  let T := S.filter (fun j => Even (shift k j))
  let g (j : ℕ) := ∑ l ∈ range (shift k j), u^l * (-1)^(shift k j - 1 - l)
  have le : #T ≤ s := (even_card sep hs hk).le
  refine ⟨∑ j ∈ S, c j * g j * value R T j,?_,?_⟩
  · rw [map_sum]
    refine Eq.trans_ne (sum_congr rfl ?_) key
    intro j hj
    rw [map_mul,map_mul,value_map]
    by_cases h : Even (shift k j)
    · have ht : j ∈ T := mem_filter.mpr ⟨hj,h⟩
      rw [value_mem ht,mul_zero,mul_zero]
    rw [show σ (g j) = (shift k j : K) from divided σ hu (Nat.not_even_iff_odd.mp h)]
  have total := congrArg₂ (· + ·) (other T le) (base T le)
  rw [← sum_add_distrib,add_zero] at total
  rw [sum_mul]
  refine Eq.trans (sum_congr rfl ?_) total
  intro j hj
  by_cases h : Even (shift k j)
  · have ht : j ∈ T := mem_filter.mpr ⟨hj,h⟩
    simp only [value_mem ht,mul_zero,zero_mul,add_zero]
  have geom : g j * (u+1) = u^shift k j + 1 := by
    simpa only [sub_neg_eq_add,(Nat.not_even_iff_odd.mp h).neg_one_pow] using
      geom_sum₂_mul u (-1) (shift k j)
  dsimp only
  linear_combination c j * value R T j * geom

/-- In characteristic zero the sign of the variation gives the missing moment. -/
theorem local_rigidity [CharZero K] (sep : s < k) (hs : Even s) (hk : Odd k) (degree : 1 < k+s)
    (σ : R →+* K) (hu : σ u = -1)
    (base : moments (nodes s k) s c)
    (other : moments (nodes s k) s (fun j => c j * u^shift k j))
    (nz : ∃ j ∈ nodes s k, σ (c j) ≠ 0) :
    ∃ b : R, σ b ≠ 0 ∧ b*(u+1) = 0 := by
  have twist : moments (nodes s k) s (fun j => σ (c j) * (-1)^shift k j) := by
    simpa only [Function.comp_def,map_mul,map_pow,hu] using other.map σ
  exact rigidity_of_moment sep hs hk σ hu base other
    (missing_moment sep hs hk degree (base.map σ) twist nz)

end ArithmeticLine.Harmonic
