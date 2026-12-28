import DepthLaw

/-!
# A single finite formula for a bounded second argument

The local pairing is the integral of one interval of
Rees cuts. Its length is one, even for wide flags.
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


theorem adic_bot (n : ℕ) [NeZero n] {t : ℝ} (ht : -1 < t) :
    (P.adicFiltration O I n).step t = ⊥ := by
  have r : (-1:ℤ) < ⌈t⌉ := Int.lt_ceil.mpr (by simpa using ht)
  apply Subtype.ext
  rw [coe_step_adicFiltration]
  change _ = P.ball n I
  exact congrArg (P.ball · I) (by omega)

theorem pairing_window (lo : 0 ≤ x) (hi : x ≤ const n) :
    L.pairing.pair y x =
      n * ∫ t in Ioc (-1:ℝ) 0, ⟪RealFiltration.indicator ((L.reesFiltration x n).step t),
        y.map (L.reduction n).subspaceHom⟫ := by
  rw [pairing_eq_increment L y x lo hi,increment,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  unfold density
  rw [adic_bot n ht.1,inner_indicator_bot,sub_zero]

theorem term_shift (c : ℝ) (n : ℕ) [NeZero n] :
    term L y (x.shift c) n = term L y x n + c * y.mean := by
  unfold term
  rw [reesFiltration_shift,inner_shift,mean_map,add_sub_right_comm]

theorem pair_shift (c : ℝ) :
    L.pairing.pair y (x.shift c) = L.pairing.pair y x + c * y.mean := by
  rw [FiltrationPairing.shift_right,one_mul]

omit [NeZero n] in
theorem shifted_bounds {a : ℝ} (lo : const a ≤ x) (hi : x ≤ const (a + n)) :
    0 ≤ x.shift (-a) ∧ x.shift (-a) ≤ const n := by
  constructor
  · intro t
    rw [step_zero,step_shift]
    have h := lo (t - -a)
    simpa only [step_const,sub_neg_eq_add,add_le_iff_nonpos_left] using h
  intro t
  rw [step_shift,step_const]
  have h := hi (t - -a)
  simpa only [step_const,sub_neg_eq_add,add_comm a (n:ℝ),add_le_add_iff_right] using h

theorem bounded_formula {a : ℝ} (lo : const a ≤ x) (hi : x ≤ const (a + n))
    (m : ℕ) (hm : n ≤ m) [NeZero m] :
    term L y x m = L.pairing.pair y x +
      n * (term L y x n - L.pairing.pair y x) / m := by
  obtain ⟨l,u⟩ := shifted_bounds x lo hi
  have p := term_formula L y (x.shift (-a)) l u m hm
  rw [← pairing_eq_increment L y _ l u,term_shift,term_shift,pair_shift] at p
  rw [add_sub_add_right_eq_sub,add_right_comm (L.pairing.pair y x)] at p
  exact add_right_cancel p

theorem adjacent {a : ℝ} (lo : const a ≤ x) (hi : x ≤ const (a + n)) :
    L.pairing.pair y x = ((n+1:ℕ):ℝ) * term L y x (n+1) - n * term L y x n := by
  rw [bounded_formula L y x lo hi (n+1) (Nat.le_succ n),mul_add,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne (n+1))),Nat.cast_add,Nat.cast_one]
  ring

end HeightGeometry.Tower
