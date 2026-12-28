import Tests
import FixedLines
import New.Vojta.Abc.Rational

/-!
# The public abc inequality on the three contact profiles

All inequalities in this file use the upstream theorem. They do
not constitute a second proof of abc.
-/

noncomputable section

open NumberField IsDedekindDomain ValuedModule RankModule Matrix PlaceModule MetricLattice
  Filter Topology Discrete Finset
open scoped House

namespace ArithmeticLine

variable {K : Type} [Field K] [NumberField K] {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : AdelicModel K)

open Asymptotics Hyperrat

/-- The constant may depend on the field K. The argument uses
the number field version, even though the slopes are rational. -/
theorem abc_contacts (ε : ℝ) (pos : 0 < ε) :
    ∃ C : ℝ, ∀ z : ℚ, z ≠ 0 → z ≠ 1 →
      axisHeight A (graph A (z : K)) ≤ (1+ε) * first A (graph A (z : K)) + C := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt pos
  refine ⟨2 ^ (18 * n + 40) * Real.log (rootDiscr K) +
      2 ^ 2 ^ (12 * n + 89) * (1 + Real.log (Module.finrank ℚ K)) ^ 2 ^ (6 * n + 31),?_⟩
  intro z h g
  have a : (z : K) ≠ 0 := by exact_mod_cast h
  have b : (z : K) ≠ 1 := by exact_mod_cast g
  have he : absLogHeight₁ (z : K) = absLogHeight₁ z := by
    conv => rhs; rw [← Rat.cast_id z]
    rw [absLogHeight₁_ratCast,absLogHeight₁_ratCast]
  rw [axes,graph_eq,← he,first_eq A h g]
  refine (Abc.abc_inequality_slope_one n a b).trans ?_
  rw [add_assoc]
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (add_le_add_right hn.le _) (logRadical_nonneg _)) _

variable {I : Type} {U : Ultrafilter I} {L : U.Scale} {x : I → ℚ} {u : Hyperrat L}

/-- The same profiles give both sides of the asymptotic estimate. -/
theorem sublinear_defect (rep : ↑x = u.1) (avoid : ∀ᶠ i in U, x i ≠ 0 ∧ x i ≠ 1) :
    (fun i => max (axisHeight A (graph A (x i : K)) - first A (graph A (x i : K))) 0)
      =o[U] L.1 :=
  little_defect A (abc_contacts A) rep avoid

/-- Over the fixed field K, the sum of the first contacts is sublinear
exactly when the differential over the subfield of small height is zero. -/
theorem first_differentials (rep : ↑x = u.1) (avoid : ∀ᶠ i in U, x i ≠ 0 ∧ x i ≠ 1) :
    (fun i => first A (graph A (x i : K))) =o[U] L.1 ↔
      ∀ D : Derivation (smallHeightField L) (Hyperrat L) (Hyperrat L), D u = 0 := by
  obtain ⟨_,bound⟩ := abc_contacts A 1 one_pos
  exact ⟨vanish_of_bound A bound rep avoid,first_small A rep avoid⟩

/-- Every fixed reduction can agree with one, although the sum of
the depth-one contacts still has positive size on the height scale. -/
theorem moving_primes (L : U.Scale) :
    ∃ u : Hyperrat L, Tendsto (fun i => (term u i : ℝ)) U (𝓝 1) ∧
      (∀ (w : HeightOneSpectrum (𝓞 K)) (n : ℕ), ∀ᶠ i in U,
        (A.lattices w).lattice (graph A (term u i : K)) n =
        (A.lattices w).lattice (graph A 1) n) ∧
      (∀ᶠ i in U, term u i ≠ 0 ∧ term u i ≠ 1) ∧
      (¬ (fun i => first A (graph A (term u i : K))) =o[U] L.1) ∧
      ∀ y, ∃ D : Derivation (smallHeightField L) (Hyperrat L) (Hyperrat L), D u = y := by
  obtain ⟨u,real',fixed,_,move⟩ := reduction_motion A L
  obtain ⟨D,hD⟩ := move 1
  have avoid := avoids_of_motion D (show D u ≠ 0 from hD.trans_ne one_ne_zero)
  refine ⟨u,real',fixed,avoid,fun small => ?_,move⟩
  exact zero_ne_one (((first_differentials A coe_term avoid).mp small D).symm.trans hD)

/-- All fixed test lines at all integer depths can fail to detect
any given nonzero derivation. The total of the first contacts at
three lines still separates the two germs. -/
theorem fixed_vs_total (L : U.Scale) :
    ∃ t ∈ smallHeightField L, t ∈ sameLimits L ∧
      (fun i => first A (graph A (term t i : K))) =o[U] L.1 ∧
      ∀ (M : Type) [AddCommGroup M] [Module (Hyperrat L) M] [Module (smallHeightField L) M]
        (D : Derivation (smallHeightField L) (Hyperrat L) M), D ≠ 0 →
        ∃ u ∈ sameContacts A t, D u ≠ D t ∧
          (¬ (fun i => first A (graph A (term u i : K))) =o[U] L.1) := by
  obtain ⟨t,small,limits,avoid,gen⟩ := generate_fixed A L
  have zero : ∀ D : Derivation (smallHeightField L) (Hyperrat L) (Hyperrat L), D t = 0 :=
    fun D => D.map_algebraMap ⟨t,small⟩
  refine ⟨t,small,limits,first_small A coe_term avoid zero,?_⟩
  intro M _ _ _ D ne
  have ex : ∃ u ∈ sameContacts A t, D u ≠ 0 := by
    by_contra! all
    exact ne (vanish_on_generators D gen all)
  obtain ⟨u,h,move⟩ := ex
  have rest : D t = 0 := D.map_algebraMap ⟨t,small⟩
  have avoid' := avoids_of_motion D move
  refine ⟨u,h,rest.symm ▸ move,fun low => ?_⟩
  have h₀ := (first_differentials A coe_term avoid').mp low
  have hu := (constants_iff A (u := u) coe_term).mpr ((differentials_iff A coe_term).mpr h₀)
  exact move (D.map_algebraMap ⟨u,hu⟩)

end ArithmeticLine
