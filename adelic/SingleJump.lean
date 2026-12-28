import ReesConvolution

/-!
# One jump measures an intersection in the finite quotient

Its size selects the depth and the first argument
can be any test filtration.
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


open scoped NNReal

theorem jump_step (T : M.Sub I) {c : ℝ≥0} (p : 0 < c) (u : ℝ) :
    (c • RealFiltration.indicator T).step u =
      if u ≤ 0 then ⊤ else if u ≤ c then T else ⊥ := by
  have v : (0:ℝ) < c := p
  rw [step_smul p.ne',step_indicator]
  simp only [zero_mul,div_le_iff₀ v,one_mul]

theorem jump_bounds (T : M.Sub I) (c : ℝ≥0) :
    0 ≤ c • RealFiltration.indicator T ∧ c • RealFiltration.indicator T ≤ const c := by
  rcases c.coe_nonneg.eq_or_lt with h|h
  · have e : c = 0 := NNReal.coe_eq_zero.mp h.symm
    simp [e,const_zero]
  constructor
  · intro t
    rw [jump_step T h,step_zero]
    split <;> simp
  intro t
  rw [jump_step T h,step_const]
  split_ifs <;> first | exact le_rfl | exact le_top | linarith

theorem jump_rees (T : M.Sub I) (n : ℕ) [NeZero n] {t : ℝ} (ht : t ∈ Ioc (-1:ℝ) 0) :
    (L.reesFiltration ((n:ℝ≥0) • RealFiltration.indicator T) n).step t =
      (L.reduction n).app T := by
  apply rees_sample
  intro j hj
  have p : (0:ℝ≥0) < n := by exact_mod_cast NeZero.pos n
  have e : (j:ℝ) + 1 ≤ n := by exact_mod_cast hj
  rw [jump_step T p,NNReal.coe_natCast,ite_eq_right (by linarith [ht.1]),ite_eq_left
    (by linarith [ht.2,Nat.cast_nonneg (α := ℝ) j])]

theorem single_jump (T : M.Sub I) (n : ℕ) [NeZero n] :
    L.pairing.pair y ((n:ℝ≥0) • RealFiltration.indicator T) =
      n * ⟪RealFiltration.indicator ((L.reduction n).app T),y.map (L.reduction n).subspaceHom⟫ := by
  obtain ⟨l,u⟩ := jump_bounds T (n:ℝ≥0)
  rw [NNReal.coe_natCast] at u
  rw [pairing_window L y _ l u]
  congr 1
  have e := setIntegral_congr_fun (μ := volume) measurableSet_Ioc
    (f := fun t => ⟪RealFiltration.indicator
        ((L.reesFiltration ((n:ℝ≥0) • RealFiltration.indicator T) n).step t),
        y.map (L.reduction n).subspaceHom⟫)
    (g := fun _ => ⟪RealFiltration.indicator ((L.reduction n).app T),
        y.map (L.reduction n).subspaceHom⟫)
    (s := Ioc (-1:ℝ) 0) (by intro t ht; dsimp only; rw [jump_rees L T n ht])
  rw [e]
  simp [Real.volume_real_Ioc]

theorem contact (S T : M.Sub I) (n : ℕ) [NeZero n] :
    L.pairing.pair (RealFiltration.indicator S) ((n:ℝ≥0) • RealFiltration.indicator T) =
      n * val ((L.reduction n).app S ⊓ (L.reduction n).app T) := by
  rw [single_jump,RealFiltration.map_indicator,inner_indicator_indicator,inf_comm]
  rfl

end HeightGeometry.Tower
