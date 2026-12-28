import RankGradient

/-!
# Discrete concavity at all depths

The new layer at depth n+1 contributes no more
than the new layer at depth n.
-/

noncomputable section
open MeasureTheory Filter Topology Set ValuedModule RankModule MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone
open scoped RealInnerProductSpace CatZeroCone

namespace HeightGeometry.Tower
variable {O K R I : Type} [CommRing O] [CommRing K] [Algebra O K]
  [CommRing R] [Algebra O R] [Fintype I]
  {M : RankModule K} {P : PlaceModule R}
  (L : P.IntegralStructure O M)

local notation "Q(" d ")" => ValuedModule.Sub (RankModule.toValuedModule (PlaceModule.adicQuotient O P d)) I
variable {m n s : ℕ} [NeZero m] [NeZero n]

variable (y x : RealFiltration (M.Sub I))


def slope (n : ℕ) [NeZero n] : ℝ := ∫ t, gradient L y x n t

theorem slope_one : slope L y x 1 = term L y x 1 := by
  rw [slope,gradient_one,(term_integral L y x 1).2,Nat.cast_one,one_mul]

theorem gradient_succ :
    gradient L y x (n+1) = density L y x (n+1) - density L y x n :=
  funext fun t => (combine L y x t).2

theorem slope_succ :
    slope L y x (n+1) = ((n+1:ℕ):ℝ) * term L y x (n+1) - n * term L y x n := by
  obtain ⟨i,v⟩ := term_integral L y x (n+1)
  obtain ⟨j,w⟩ := term_integral L y x n
  rw [slope,gradient_succ]
  simp only [Pi.sub_apply,integral_sub i j,v,w]

theorem integrable_marginal (n : ℕ) [NeZero n] (t : ℝ) :
    Integrable (marginal L y x n t) := by
  revert ‹NeZero n›
  match n with
  | 0 => intro h; exact (h.out rfl).elim
  | 1 => intro; rw [marginal_one]; exact (charge_integral L y x 1 t).1
  | k+2 => intro; exact (combine L y x (n := k+1) t).1

theorem integrable_gradient (n : ℕ) [NeZero n] :
    Integrable (gradient L y x n) := by
  revert ‹NeZero n›
  match n with
  | 0 => intro h; exact (h.out rfl).elim
  | 1 => intro; rw [gradient_one]; exact (term_integral L y x 1).1
  | k+2 =>
    intro
    rw [gradient_succ (n := k+1)]
    exact (term_integral L y x (k+2)).1.sub (term_integral L y x (k+1)).1

theorem gradient_le (t : ℝ) :
    gradient L y x (n+1) t ≤ gradient L y x n (t+1) :=
  integral_mono (integrable_marginal ..) (integrable_marginal ..)
    (marginal_le L y x t)

theorem concave_depth :
    slope L y x (n+1) ≤ slope L y x n := by
  rw [slope,slope,← integral_add_right_eq_self (gradient L y x n) 1]
  exact integral_mono (integrable_gradient L y x (n+1))
    ((integrable_gradient L y x n).comp_add_right 1) (gradient_le L y x)

end HeightGeometry.Tower
