import ReesSlice

/-!
# The finite term of the local pairing

Multiply the pairing by the depth. Its integral then
uses the lengths of submodules in the finite quotient.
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

def term (n : ℕ) [NeZero n] : ℝ :=
  ⟪y.map (L.reduction n).subspaceHom,L.reesFiltration x n⟫ -
    ⟪y.map (L.reduction n).subspaceHom,P.adicFiltration O I n⟫

def density (n : ℕ) [NeZero n] (t : ℝ) : ℝ :=
  n * (⟪RealFiltration.indicator ((L.reesFiltration x n).step t),
        y.map (L.reduction n).subspaceHom⟫ -
       ⟪RealFiltration.indicator ((P.adicFiltration O I n).step t),
        y.map (L.reduction n).subspaceHom⟫)

section
variable {D : Type*} [CompleteMetricLattice D] (X Y Z : RealFiltration D)

theorem difference_inner :
    Integrable (fun t => ⟪RealFiltration.indicator (X.step t),Z⟫ -
        ⟪RealFiltration.indicator (Y.step t),Z⟫) ∧
    (∫ t, ⟪RealFiltration.indicator (X.step t),Z⟫ -
        ⟪RealFiltration.indicator (Y.step t),Z⟫) = ⟪Z,X⟫ - ⟪Z,Y⟫ := by
  have h := X.integrable_inner_indicator_sub Z
  have k := Y.integrable_inner_indicator_sub Z
  refine ⟨?_,?_⟩
  · simpa only [Pi.sub_def,sub_sub_sub_cancel_right] using! h.sub k
  rw [CatZeroCone.inner_comm Z X,CatZeroCone.inner_comm Z Y,inner_eq_lovasz X Z,
    inner_eq_lovasz Y Z,lovasz,lovasz,← integral_sub h k]
  simp only [sub_sub_sub_cancel_right]

end

theorem term_integral (n : ℕ) [NeZero n] :
    Integrable (density L y x n) ∧
      (∫ t, density L y x n t) = n * term L y x n := by
  obtain ⟨i,h⟩ := difference_inner (L.reesFiltration x n)
    (P.adicFiltration O I n) (y.map (L.reduction n).subspaceHom)
  refine ⟨i.const_mul _,?_⟩
  unfold density term
  rw [integral_const_mul,h]

end HeightGeometry.Tower
