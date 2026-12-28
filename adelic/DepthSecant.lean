import DepthMean

/-!
# The marginal contribution also decreases to the pairing

Every forward secant is bounded by the left slope.
Letting the right endpoint tend to infinity gives
a lower bound for each slope.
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


theorem slope_anti (h : n ≤ m) : slope L y x m ≤ slope L y x n := by
  revert ‹NeZero m›
  induction m, h using Nat.le_induction with
  | base => intro; exact le_rfl
  | succ k hk ih =>
    intro
    have z : NeZero k := ⟨(lt_of_lt_of_le (NeZero.pos n) hk).ne'⟩
    exact (concave_depth L y x (n := k)).trans (@ih z)

theorem forward_secant (h : n ≤ m) : m * term L y x m ≤
    n * term L y x n + ((m:ℝ)-n) * slope L y x n := by
  revert ‹NeZero m›
  induction m, h using Nat.le_induction with
  | base => intro; simp
  | succ k hk ih =>
    intro
    have z : NeZero k := ⟨(lt_of_lt_of_le (NeZero.pos n) hk).ne'⟩
    have v := slope_anti L y x (le_trans hk (Nat.le_succ k))
    rw [slope_succ,Nat.cast_add,Nat.cast_one] at v
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [v,@ih z]

theorem pairing_le_slope (n : ℕ) [NeZero n] :
    L.pairing.pair y x ≤ slope L y x n := by
  have cast : Tendsto (fun k : ℕ+ => ((k:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have h := tendsto_const_nhds (x := slope L y x n) |>.add
    (cast.const_div_atTop (n * (term L y x n - slope L y x n)))
  rw [add_zero] at h
  refine le_of_tendsto_of_tendsto (ordinary_pairing L y x).1 h ?_
  filter_upwards [tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop n)] with m hm
  have p : (0:ℝ) < (m:ℕ) := by exact_mod_cast m.pos
  apply le_of_mul_le_mul_left _ p
  rw [mul_add,mul_div_cancel₀ _ p.ne']
  linarith only [forward_secant L y x hm]

theorem slope_tendsto :
    Tendsto (fun n : ℕ+ => slope L y x n) atTop (𝓝 (L.pairing.pair y x)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ordinary_pairing L y x).1
    (fun n => pairing_le_slope L y x n) (fun _ => slope_average L y x)

theorem bounded_slope {a : ℝ} (lo : const a ≤ x) (hi : x ≤ const (a + n)) :
    slope L y x (n+1) = L.pairing.pair y x :=
  (slope_succ L y x).trans (adjacent L y x lo hi).symm

end HeightGeometry.Tower
