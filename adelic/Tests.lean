import First
import Reduction

/-!
# Two tests for the first layer

For rational points the abc inequality is equivalent to a
sublinear bound on the positive difference between the height
and the first layer of contact. A weaker test asks only whether
the first layer detects vanishing of all relative differentials.
Its converse gives a linear height bound with unspecified slope.

The arguments in this file do not use the proof of abc.
-/

noncomputable section

open NumberField IsDedekindDomain ValuedModule RankModule Matrix PlaceModule MetricLattice
  Filter Topology Discrete Finset
open scoped House

namespace ArithmeticLine

variable {K : Type} [Field K] [NumberField K] {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : AdelicModel K)

open Asymptotics Hyperrat

variable {I : Type} {U : Ultrafilter I} {L : U.Scale} {x : I → ℚ} {u : Hyperrat L}

/-- The count of first contacts is at most three times the height
plus a constant. This direction needs no Diophantine estimate. -/
theorem first_small (rep : ↑x = u.1) (avoid : ∀ᶠ i in U, x i ≠ 0 ∧ x i ≠ 1)
    (zero : ∀ D : Derivation (smallHeightField L) (Hyperrat L) (Hyperrat L), D u = 0) :
    (fun i => first A (graph A (x i : K))) =o[U] L.1 := by
  have small := (differentials_iff A rep).mpr zero
  refine IsBigO.trans_isLittleO ?_
    ((small.const_mul_left 3).add (L.const_isLittleO (Real.log 2)))
  refine IsBigO.of_bound 1 ?_
  filter_upwards [avoid] with i hi
  simp only [first_eq A hi.1 hi.2,graph_eq,Real.norm_eq_abs,one_mul,
    abs_of_nonneg (logRadical_nonneg _)]
  exact (radical_upper (K := K) hi.1 hi.2).trans (le_abs_self _)

/-- The substantial direction only needs a fixed linear estimate. -/
theorem vanish_of_bound {B C : ℝ}
    (bound : ∀ z : ℚ, z ≠ 0 → z ≠ 1 → axisHeight A (graph A (z : K)) ≤
      B * first A (graph A (z : K)) + C)
    (rep : ↑x = u.1) (avoid : ∀ᶠ i in U, x i ≠ 0 ∧ x i ≠ 1)
    (small : (fun i => first A (graph A (x i : K))) =o[U] L.1) :
    ∀ D : Derivation (smallHeightField L) (Hyperrat L) (Hyperrat L), D u = 0 := by
  apply (axes_differentials A rep).mp
  refine IsBigO.trans_isLittleO ?_ ((small.const_mul_left B).add (L.const_isLittleO C))
  refine IsBigO.of_bound 1 ?_
  filter_upwards [avoid] with i hi
  simp only [Real.norm_eq_abs,one_mul]
  rw [abs_of_nonneg (show 0 ≤ axisHeight A (graph A (x i : K)) from by
    rw [axes,graph_eq]; exact absLogHeight₁_nonneg _)]
  exact (bound _ hi.1 hi.2).trans (le_abs_self _)

private theorem first_nonneg (z : ℚ) : 0 ≤ first A (graph A (z : K)) :=
  truncatedCount_nonneg

private theorem axis_nonneg (z : ℚ) : 0 ≤ axisHeight A (graph A (z : K)) := by
  rw [axes,graph_eq]
  exact absLogHeight₁_nonneg _

private theorem scale_from_height (y : ℕ → ℚ)
    (large : ∀ n : ℕ, (n : ℝ) < axisHeight A (graph A (y n : K))) :
    ∃ (S : (hyperfilter ℕ).Scale) (z : Hyperrat S),
      ↑y = z.1 ∧ ∀ n, S.1 n = axisHeight A (graph A (y n : K)) := by
  let H (n) := axisHeight A (graph A (y n : K))
  have tend : Tendsto H (hyperfilter ℕ) atTop :=
    tendsto_atTop_mono (fun n => (large n).le)
      (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)
  let S : (hyperfilter ℕ).Scale := ⟨H,tend⟩
  have mem := (field_iff A y S).mpr (by
    change (fun n => graphHeight A (y n)) =O[hyperfilter ℕ] H
    simpa only [H,axes] using isBigO_refl H (hyperfilter ℕ))
  exact ⟨S,⟨_,mem⟩,rfl,fun _ => rfl⟩

/-- Vanishing detected by the first layer at all scales forces
some linear height bound. One nonprincipal ultrafilter suffices. -/
theorem bound_of_vanishing
    (test : ∀ (S : (hyperfilter ℕ).Scale) (z : Hyperrat S) (y : ℕ → ℚ),
      ↑y = z.1 → (∀ i, y i ≠ 0 ∧ y i ≠ 1) →
      (fun i => first A (graph A (y i : K))) =o[hyperfilter ℕ] S.1 →
      ∀ D : Derivation (smallHeightField S) (Hyperrat S) (Hyperrat S), D z = 0) :
    ∃ B : ℝ, ∀ z : ℚ, z ≠ 0 → z ≠ 1 →
      axisHeight A (graph A (z : K)) ≤ B * (first A (graph A (z : K)) + 1) := by
  by_contra! fail
  choose y h g bad using fun n : ℕ => fail (n:ℝ)
  have large (n : ℕ) : (n : ℝ) < axisHeight A (graph A (y n : K)) := by
    refine lt_of_le_of_lt ?_ (bad n)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (first_nonneg A (y n))]
  obtain ⟨S,z,rep,hs⟩ := scale_from_height A y large
  have small : (fun i => first A (graph A (y i : K))) =o[hyperfilter ℕ] S.1 := by
    apply IsLittleO.of_bound
    intro c pos
    have high : Tendsto (fun n : ℕ => (n : ℝ)) (hyperfilter ℕ) atTop :=
      tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop
    filter_upwards [high.eventually_ge_atTop (1/c)] with n hn
    rw [Real.norm_eq_abs,abs_of_nonneg (first_nonneg ..),hs,Real.norm_eq_abs,
      abs_of_nonneg (axis_nonneg ..)]
    have inv := (div_le_iff₀ pos).mp hn
    have t := mul_le_mul_of_nonneg_right inv (first_nonneg A (y n))
    have b := mul_lt_mul_of_pos_left (bad n) pos
    nlinarith [mul_nonneg pos.le (Nat.cast_nonneg (α := ℝ) n)]
  have zero := (axes_differentials A rep).mpr
    (test S z y rep (fun n => ⟨h n,g n⟩) small)
  obtain ⟨n,hn,ine⟩ := (S.eventually_pos.and (zero.def (by norm_num : (0:ℝ) < 1/2))).exists
  rw [← hs,Real.norm_eq_abs,abs_of_pos hn] at ine
  linarith

/-- The sharp estimate at the level of germs. Only the positive
part of the difference must be small. -/
theorem little_defect
    (bound : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℚ, z ≠ 0 → z ≠ 1 →
      axisHeight A (graph A (z : K)) ≤ (1+ε) * first A (graph A (z : K)) + C)
    (rep : ↑x = u.1) (avoid : ∀ᶠ i in U, x i ≠ 0 ∧ x i ≠ 1) :
    (fun i => max (axisHeight A (graph A (x i : K)) - first A (graph A (x i : K))) 0)
      =o[U] L.1 := by
  have growth : (fun i => first A (graph A (x i : K))) =O[U] L.1 := by
    refine IsBigO.trans ?_ (((isBigO_of_coe_eq rep).const_mul_left 3).add
      (L.const_isLittleO (Real.log 2)).isBigO)
    refine IsBigO.of_bound 1 ?_
    filter_upwards [avoid] with i hi
    simp only [first_eq A hi.1 hi.2,Real.norm_eq_abs,one_mul,abs_of_nonneg (logRadical_nonneg _)]
    exact (radical_upper (K := K) hi.1 hi.2).trans (le_abs_self _)
  obtain ⟨B,b,hB⟩ := growth.exists_pos
  apply IsLittleO.of_bound
  intro c hc
  let ε := c / (2*B)
  have pos : 0 < ε := by unfold ε; positivity
  obtain ⟨C,hC⟩ := bound ε pos
  filter_upwards [avoid,hB.bound,(L.const_isLittleO C).def (half_pos hc)] with i hi h₁ h₂
  have eq : ε * B = c/2 := by unfold ε; field_simp
  have scaled := mul_le_mul_of_nonneg_left h₁ pos.le
  rw [Real.norm_eq_abs,abs_of_nonneg (first_nonneg ..),← mul_assoc,eq] at scaled
  have constant := (le_abs_self C).trans (by rwa [Real.norm_eq_abs] at h₂ :
    |C| ≤ c/2 * ‖L.1 i‖)
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right ..)]
  exact max_le (by linarith [hC _ hi.1 hi.2]) (mul_nonneg hc.le (norm_nonneg _))

/-- A failure at any fixed positive epsilon would survive
normalization by the heights of a sequence of violations. -/
theorem bound_of_little_defect
    (test : ∀ (S : (hyperfilter ℕ).Scale) (z : Hyperrat S) (y : ℕ → ℚ),
      ↑y = z.1 → (∀ n, y n ≠ 0 ∧ y n ≠ 1) →
      (fun i => max (axisHeight A (graph A (y i : K)) - first A (graph A (y i : K))) 0)
        =o[hyperfilter ℕ] S.1) (ε : ℝ) (pos : 0 < ε) :
    ∃ C : ℝ, ∀ z : ℚ, z ≠ 0 → z ≠ 1 →
      axisHeight A (graph A (z : K)) ≤ (1+ε) * first A (graph A (z : K)) + C := by
  by_contra! fail
  choose y h g bad using fun n : ℕ => fail (n:ℝ)
  have large (n : ℕ) : (n : ℝ) < axisHeight A (graph A (y n : K)) :=
    lt_of_le_of_lt (le_add_of_nonneg_left
      (mul_nonneg (by positivity : 0 ≤ 1+ε) (first_nonneg A (y n)))) (bad n)
  obtain ⟨S,z,rep,hs⟩ := scale_from_height A y large
  have small := test S z y rep (fun n => ⟨h n,g n⟩)
  obtain ⟨n,hn,near⟩ := (S.eventually_pos.and
    (small.def (show 0 < ε/(1+ε) by positivity))).exists
  let H := axisHeight A (graph A (y n : K))
  let R := first A (graph A (y n : K))
  have le : H-R ≤ ε/(1+ε) * S.1 n := (le_max_left (H-R) 0).trans <| by
    rwa [Real.norm_eq_abs,abs_of_nonneg (le_max_right ..),Real.norm_eq_abs,abs_of_pos hn] at near
  rw [hs,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 1+ε)] at le
  have b : (1+ε)*R + n < H := bad n
  change (H-R)*(1+ε) ≤ ε*H at le
  linarith [Nat.cast_nonneg (α := ℝ) n]

end ArithmeticLine
