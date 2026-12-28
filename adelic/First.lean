import Readout

/-!
# The first layer of the three contact profiles

Depth one detects the support of the radical in abc. Arbitrary
depths against two of the same lines give the full height. Both
measurements use the local pairing on the square of the module.
-/

noncomputable section

open NumberField IsDedekindDomain ValuedModule RankModule Matrix PlaceModule MetricLattice
  Filter Topology Discrete Finset
open scoped House

namespace ArithmeticLine

variable {K : Type} [Field K] [NumberField K] {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : AdelicModel K)

open RealFiltration
open scoped NNReal

variable (v : HeightOneSpectrum (𝓞 K))

private theorem first_order {d : 𝓞 K} (ne : d ≠ 0) :
    min (1:ℝ) (divisor d v : ℝ) = 1 ↔ d ∈ v.asIdeal := by
  rw [min_eq_left_iff,coe_divisor,RingOfIntegers.coe_eq_algebraMap]
  simpa using (show ((↑(1:ℕ) : ℤ) : ℝ) ≤
      (v.ord (algebraMap (𝓞 K) K d) : ℝ) ↔ d ∈ v.asIdeal ^ (1:ℕ) from
    Int.cast_le.trans (v.le_ord_iff_mem_pow ne))

private theorem unit_iff (x : ℚ) :
    (v.valuation K (x : K) = 1 ∧ v.valuation K ((x : K) - 1) = 1) ↔
      ((x.num : 𝓞 K) ∉ v.asIdeal ∧ ((x.num : 𝓞 K) - (x.den : 𝓞 K)) ∉ v.asIdeal ∧
      (x.den : 𝓞 K) ∉ v.asIdeal) := by
  let a : 𝓞 K := x.num
  let b : 𝓞 K := x.den
  have cop : IsCoprime a b := by
    simpa [a,b] using x.isCoprime_num_den.map (Int.castRingHom (𝓞 K))
  have eq : (a : K) = (b : K) * (x : K) := by
    have h := (congrArg (Rat.cast (K := K)) x.den_mul_eq_num).symm
    simp only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast] at h
    simpa [a,b] using h
  have sub : ((a-b : 𝓞 K) : K) = (b : K) * ((x : K) - 1) := by
    rw [show ((a-b : 𝓞 K) : K) = (a : K) - (b : K) from map_sub (algebraMap (𝓞 K) K) a b,
      eq,mul_sub,mul_one]
  have unit (z : 𝓞 K) : z ∉ v.asIdeal ↔ v.valuation K (z : K) = 1 :=
    v.valuation_eq_one_iff_notMem.symm
  change _ ↔ a ∉ v.asIdeal ∧ a-b ∉ v.asIdeal ∧ b ∉ v.asIdeal
  rw [unit a,unit (a-b),unit b,eq,sub,map_mul,map_mul]
  constructor
  · rintro ⟨h,g⟩
    have h' : v.valuation K (b : K) = 1 := by
      by_contra bad
      have mb : b ∈ v.asIdeal := by by_contra z; exact bad ((unit b).mp z)
      have ma : a ∈ v.asIdeal := by
        by_contra z
        have u := (unit a).mp z
        rw [eq,map_mul,h,mul_one] at u
        exact bad u
      obtain ⟨s,t,e⟩ := cop
      exact v.isPrime.one_notMem (e ▸ v.asIdeal.add_mem
        (v.asIdeal.mul_mem_left s ma) (v.asIdeal.mul_mem_left t mb))
    simp [h,g,h']
  rintro ⟨h,g,u⟩
  simpa [u] using And.intro h g

/-- Count each finite prime at which one of the three contacts
has length one at depth one. The public count requires finite support. -/
def first (P : A.M.Sub (Fin 2)) : ℝ :=
  truncatedCount {w : HeightOneSpectrum (𝓞 K) |
    (A.lattices w).pairing.pair (indicator P) (indicator (graph A 0)) = 1 ∨
    (A.lattices w).pairing.pair (indicator P) (indicator (graph A 1)) = 1 ∨
    (A.lattices w).pairing.pair (indicator P) (indicator (infinity A)) = 1}

theorem first_iff {x : ℚ} (h : x ≠ 0) (g : x ≠ 1) :
    let P := graph A (x : K)
    ((A.lattices v).pairing.pair (indicator P) (indicator (graph A 0)) = 1 ∨
     (A.lattices v).pairing.pair (indicator P) (indicator (graph A 1)) = 1 ∨
     (A.lattices v).pairing.pair (indicator P) (indicator (infinity A)) = 1) ↔
      v.valuation K (x : K) ≠ 1 ∨ v.valuation K ((x : K)-1) ≠ 1 := by
  have a : (x.num : 𝓞 K) ≠ 0 := by simpa using cross_ne (K := K) h
  have b : (x.den : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  have c : (x.num : 𝓞 K) - (x.den : 𝓞 K) ≠ 0 := by simpa using cross_ne (K := K) g
  have e := graph_contact A v h 1
  have f := graph_contact A v g 1
  have l := infinity_contact A x v 1
  simp at e f l
  dsimp only
  rw [e,f,l,first_order v a,first_order v c,first_order v b]
  exact (not_iff_not.mp (by simp only [not_or,not_not,unit_iff]))

/-- Exact identification with the radical of the public theorem.
The weights and ramification are those of K. -/
theorem first_eq {x : ℚ} (h : x ≠ 0) (g : x ≠ 1) :
    first A (graph A (x : K)) = logRadical (x : K) := by
  unfold first logRadical
  apply congrArg truncatedCount
  exact Set.ext fun w => first_iff A w h g

/-- A coarse estimate in the easy direction, independent of abc.
The product of the three unsigned determinants is at most twice
the cube of the multiplicative height. -/
theorem radical_upper {x : ℚ} (h : x ≠ 0) (g : x ≠ 1) :
    logRadical (x : K) ≤ 3 * absLogHeight₁ x + Real.log 2 := by
  let a := x.num
  let b : ℤ := x.den
  let N := (a*b*(a-b)).natAbs
  have ha : a ≠ 0 := mt Rat.num_eq_zero.mp h
  have hb : b ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  have hc : a-b ≠ 0 := by
    have e := cross_ne (K := K) g
    simp at e
    intro eq
    apply e
    simpa [a,b] using congrArg (Int.cast (R := 𝓞 K)) eq
  have ne : N ≠ 0 := Int.natAbs_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha hb) hc)
  have log_le : Real.log N ≤ 3 * absLogHeight₁ x + Real.log 2 := by
    have bound := Rat.absLogHeight₁_le_iff (q := x) |>.mp le_rfl
    let M := Real.exp (absLogHeight₁ x)
    have u : |(a:ℝ)| ≤ M := bound.1
    have w : |(b:ℝ)| ≤ M := by simpa [b] using bound.2
    have t : |(a:ℝ)-(b:ℝ)| ≤ M+M :=
      (abs_sub _ _).trans (add_le_add u w)
    rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ne)),
      Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    have pow : Real.exp (3 * absLogHeight₁ x) = M^3 := by
      simpa [M] using Real.exp_nat_mul (absLogHeight₁ x) 3
    rw [pow]
    calc (N : ℝ)
      _ = |(a:ℝ)| * |(b:ℝ)| * |(a:ℝ)-(b:ℝ)| := by simp [N,abs_mul]
      _ ≤ M*M*(M+M) := mul_le_mul (mul_le_mul u w (abs_nonneg _) (Real.exp_pos _).le) t
        (abs_nonneg _) (by unfold M; positivity)
      _ = M^3*2 := by ring
  apply le_trans _ log_le
  apply truncatedCount_le_log_of_p_dvd ne
  intro w hit
  change w.valuation K (x : K) ≠ 1 ∨ w.valuation K ((x : K)-1) ≠ 1 at hit
  have div : ((a*b*(a-b) : ℤ) : 𝓞 K) ∈ w.asIdeal := by
    have bad : ¬ (w.valuation K (x : K) = 1 ∧ w.valuation K ((x : K)-1) = 1) := by
      tauto
    rw [unit_iff] at bad
    push Not at bad
    simp only [Int.cast_mul,Int.cast_sub]
    by_cases ma : (a : 𝓞 K) ∈ w.asIdeal
    · exact w.asIdeal.mul_mem_right _ (w.asIdeal.mul_mem_right _ ma)
    by_cases mc : (a:𝓞 K) - (b:𝓞 K) ∈ w.asIdeal
    · exact w.asIdeal.mul_mem_left _ mc
    have mb : (b : 𝓞 K) ∈ w.asIdeal := by
      simpa [b] using bad ma (by simpa [a,b] using mc)
    exact w.asIdeal.mul_mem_right _ (w.asIdeal.mul_mem_left _ mb)
  rw [← w.natCast_mem_iff]
  rcases Int.natAbs_eq (a*b*(a-b)) with eq|eq
  · rw [eq,Int.cast_natCast] at div
    exact div
  rw [eq,Int.cast_neg,Int.cast_natCast,neg_mem_iff] at div
  exact div

end ArithmeticLine
