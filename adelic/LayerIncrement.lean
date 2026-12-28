import ExtraLayer

/-!
# The first difference at each depth

After the depth reaches the width of the jumps,
each increase adds the same integral over one unit interval.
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


def increment (n : ℕ) [NeZero n] : ℝ :=
  ∫ t in Ioc (-1:ℝ) 0, density L y x n t

theorem increment_succ (lo : 0 ≤ x) (hi : x ≤ const n) :
    increment L y x (n+1) = increment L y x n :=
  setIntegral_congr_fun measurableSet_Ioc fun _ h => density_right L y x lo hi h.1

theorem lower_integral (lo : 0 ≤ x) :
    (∫ t in Iic (-1:ℝ), density L y x (n+1) t) =
      ∫ t in Iic (0:ℝ), density L y x n t := by
  rw [← integral_indicator measurableSet_Iic,← integral_indicator measurableSet_Iic,
    ← integral_add_right_eq_self ((Iic (0:ℝ)).indicator (density L y x n)) 1]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  by_cases h : t ≤ -1
  · rw [Set.indicator_of_mem (show t ∈ Iic (-1:ℝ) from h),
      Set.indicator_of_mem (show t+1 ∈ Iic (0:ℝ) from show t+1 ≤ 0 by linarith)]
    exact density_left L y x lo h
  rw [Set.indicator_of_notMem (show t ∉ Iic (-1:ℝ) from h),
    Set.indicator_of_notMem (show t+1 ∉ Iic (0:ℝ) from show ¬t+1 ≤ 0 by linarith)]

theorem term_succ (lo : 0 ≤ x) (hi : x ≤ const n) :
    ((n+1:ℕ):ℝ) * term L y x (n+1) = n * term L y x n + increment L y x n := by
  obtain ⟨ig,g⟩ := term_integral L y x (n+1)
  obtain ⟨ifn,f⟩ := term_integral L y x n
  have s := Iic_union_Ioc_eq_Iic (show (-1:ℝ) ≤ 0 by norm_num)
  have a := setIntegral_union (Iic_disjoint_Ioc (le_refl (-1:ℝ))) measurableSet_Ioc
    ifn.integrableOn (ifn.integrableOn (s := Ioc (-1) 0))
  rw [s] at a
  have u : (∫ t in (Iic (-1:ℝ))ᶜ, density L y x (n+1) t) =
      ∫ t in (Iic (-1:ℝ))ᶜ, density L y x n t :=
    setIntegral_congr_fun measurableSet_Iic.compl fun _ h =>
      density_right L y x lo hi (lt_of_not_ge h)
  rw [← g,← f,← integral_add_compl (measurableSet_Iic (a := (-1:ℝ))) ig,
    ← integral_add_compl (measurableSet_Iic (a := (-1:ℝ))) ifn,lower_integral L y x lo,
    u,a,increment,add_right_comm]

end HeightGeometry.Tower
