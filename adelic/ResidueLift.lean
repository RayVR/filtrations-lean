import CutLength

/-!
# Loss in the first layer

Restrict a long lift to a short one. Every residue
that has a long lift has a short lift. The implication
is an equivalence for either trivial subspace.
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


theorem residue_le (t : ℝ) (S : M.Sub I) :
    residue L x (n+1) t S ≤ residue L x n (t+1) S := by
  have h := show 0 + n ≤ n+1 by omega
  have eq : t + (((n+1:ℕ):ℝ)-(0:ℕ)-n) = t + 1 := by push_cast; ring
  have r := first_weak h ((L.reduction (n+1)).app S) ((L.reesFiltration x (n+1)).step t)
  have a := first_adic h ((L.reduction (n+1)).app S) t
  rw [slice_reduction,slice_rees,eq] at r
  rw [slice_reduction,slice_adic,eq] at a
  exact sub_le_sub r a.ge

theorem residue_zero (t a : ℝ) :
    residue L x (n+1) t ((0 : RealFiltration (M.Sub I)).step a) =
      residue L x n (t+1) ((0 : RealFiltration (M.Sub I)).step a) := by
  have h := show 0 + n ≤ n+1 by omega
  have eq : t + (((n+1:ℕ):ℝ)-(0:ℕ)-n) = t + 1 := by push_cast; ring
  simp only [residue,step_zero]
  split
  · simp only [Reduction.app_top,top_inf_eq]
    rw [← first_slice h ((L.reesFiltration x (n+1)).step t),
      ← first_slice h ((P.adicFiltration O I (n+1)).step t),slice_rees,slice_adic,eq]
  simp only [Reduction.app_bot,bot_inf_eq,sub_self]

def charge (n : ℕ) [NeZero n] (t a : ℝ) : ℝ :=
  cutLength L x n t (y.step a) - cutLength L x n t ((0 : RealFiltration (M.Sub I)).step a)

def marginal (n : ℕ) [NeZero n] (t a : ℝ) : ℝ :=
  residue L x n t (y.step a) - residue L x n t ((0 : RealFiltration (M.Sub I)).step a)

theorem marginal_le (t a : ℝ) : marginal L y x (n+1) t a ≤ marginal L y x n (t+1) a :=
  sub_le_sub (residue_le L x _ _) (residue_zero L x _ _).ge

theorem marginal_succ (t a : ℝ) :
    marginal L y x (n+1) t a = charge L y x (n+1) t a - charge L y x n t a := by
  unfold marginal charge
  rw [← cut_difference L x (n := n),← cut_difference L x (n := n)]
  ring

theorem marginal_one (t : ℝ) : marginal L y x 1 t = charge L y x 1 t := by
  funext a
  simp only [charge,marginal,cut_one]

end HeightGeometry.Tower
