import DepthSlope
import LocalWindow

/-!
# The ordinary limit equals the public pairing

A concave sequence that starts at zero has
nonincreasing means. A limit along the given
ultrafilter then determines the infimum.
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


theorem slope_average :
    slope L y x n ≤ term L y x n := by
  have p := NeZero.pos n
  revert ‹NeZero n›
  induction n, p using Nat.le_induction with
  | base => intro; exact (slope_one L y x).le
  | succ k hk ih =>
    intro
    have z : NeZero k := ⟨Nat.ne_of_gt hk⟩
    have a := (concave_depth L y x (n := k)).trans (@ih z)
    have b := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have e := slope_succ L y x (n := k)
    rw [Nat.cast_add,Nat.cast_one] at e
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (k:ℝ)+1)
    linarith only [b,e]

theorem term_succ_le : term L y x (n+1) ≤ term L y x n := by
  have p := (concave_depth L y x (n := n)).trans (slope_average L y x)
  rw [slope_succ,Nat.cast_add,Nat.cast_one] at p
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (n:ℝ)+1)
  linarith only [p]

theorem depth_anti (h : n ≤ m) : term L y x m ≤ term L y x n := by
  revert ‹NeZero m›
  induction m, h using Nat.le_induction with
  | base => intro; exact le_rfl
  | succ k hk ih =>
    intro
    have z : NeZero k := ⟨(lt_of_lt_of_le (NeZero.pos n) hk).ne'⟩
    exact (term_succ_le L y x (n := k)).trans (@ih z)

theorem hyper_pairing : Tendsto (fun k : ℕ+ => term L y x k) (hyperfilter ℕ+)
    (𝓝 (L.pairing.pair y x)) :=
  FiltrationPairing.tendsto_ofTower x y (fun k => (L.reduction k).subspaceHom)
    (fun k => P.adicFiltration O I k)

theorem pairing_le_term (n : ℕ) [NeZero n] :
    L.pairing.pair y x ≤ term L y x n := by
  apply le_of_tendsto (hyper_pairing L y x)
  apply hyper_top
  filter_upwards [tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop n)]
    with k hk using depth_anti L y x hk

theorem ordinary_pairing :
    Tendsto (fun k : ℕ+ => term L y x k) atTop (𝓝 (L.pairing.pair y x)) ∧
    (⨅ k : ℕ+, term L y x k) = L.pairing.pair y x := by
  have h : Antitone fun k : ℕ+ => term L y x k := fun _ _ le => depth_anti L y x le
  have b : BddBelow (range fun k : ℕ+ => term L y x k) :=
    ⟨L.pairing.pair y x,by rintro _ ⟨k,rfl⟩; exact pairing_le_term L y x k⟩
  have lim := tendsto_atTop_ciInf h b
  have e := tendsto_nhds_unique (lim.mono_left hyper_top) (hyper_pairing L y x)
  exact ⟨e ▸ lim,e⟩

end HeightGeometry.Tower
