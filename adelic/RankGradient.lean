import ResidueLift

/-!
# Marginal rank as a derivative in the depth

First integrate over the steps of the test flag.
Then integrate over the Rees cuts. No boundedness
assumption on either flag enters the comparison.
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


theorem level_integral (Z : Q(n)) :
    let f := fun a =>
      val ((L.reduction n).app (y.step a) ⊓ Z) -
      val ((L.reduction n).app ((0 : RealFiltration (M.Sub I)).step a) ⊓ Z)
    Integrable f ∧ (∫ a, f a) = ⟪RealFiltration.indicator Z,y.map (L.reduction n).subspaceHom⟫ := by
  let r := (L.reduction n).subspaceHom (ι := I)
  have v := difference_inner (y.map r) (RealFiltration.map r 0) (RealFiltration.indicator Z)
  rw [RealFiltration.map_zero r,CatZeroCone.inner_zero_right,sub_zero] at v
  simp only [step_map,inner_indicator_indicator] at v
  have eq (a : ℝ) : (0 : RealFiltration Q(n)).step a =
      (L.reduction n).app ((0 : RealFiltration (M.Sub I)).step a) := by
    rw [← RealFiltration.map_zero r,step_map]
    rfl
  simp only [eq] at v
  exact v

theorem charge_integral (n : ℕ) [NeZero n] (t : ℝ) :
    Integrable (charge L y x n t) ∧ (∫ a, charge L y x n t a) = density L y x n t := by
  obtain ⟨ir,r⟩ := level_integral L y ((L.reesFiltration x n).step t)
  obtain ⟨ia,u⟩ := level_integral L y ((P.adicFiltration O I n).step t)
  have h := (ir.sub ia).const_mul (n:ℝ)
  simp only [Pi.sub_def] at h
  have e (a b c d : ℝ) : n * (a - b) - n * (c - d) = n * (a - c - (b - d)) := by ring
  unfold charge
  simp only [cutLength,e,density]
  exact ⟨h,by rw [integral_const_mul,integral_sub ir ia,r,u]⟩

def gradient (n : ℕ) [NeZero n] (t : ℝ) : ℝ :=
  ∫ a, marginal L y x n t a

theorem gradient_one : gradient L y x 1 = density L y x 1 := by
  funext t
  rw [gradient,marginal_one]
  exact (charge_integral L y x 1 t).2

theorem combine (t : ℝ) :
    Integrable (marginal L y x (n+1) t) ∧ gradient L y x (n+1) t =
      density L y x (n+1) t - density L y x n t := by
  obtain ⟨i,v⟩ := charge_integral L y x (n+1) t
  obtain ⟨j,w⟩ := charge_integral L y x n t
  have e : marginal L y x (n+1) t = charge L y x (n+1) t - charge L y x n t :=
    funext (marginal_succ L y x t)
  rw [gradient,e]
  exact ⟨i.sub j,by simp only [Pi.sub_apply,integral_sub i j,v,w]⟩

end HeightGeometry.Tower
