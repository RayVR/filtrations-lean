import LayerIncrement

/-!
# Exact stabilization of depth differences

The normalized term can still vary at large depth.
Its error is a fixed constant divided by the depth.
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


theorem affine_depth (lo : 0 ≤ x) (hi : x ≤ const n)
    (m : ℕ) (hm : n ≤ m) [NeZero m] :
    increment L y x m = increment L y x n ∧
      m * term L y x m = n * term L y x n + ((m:ℝ)-n) * increment L y x n := by
  revert ‹NeZero m›
  induction m, hm using Nat.le_induction with
  | base => intro; simp
  | succ k hk ih =>
    intro
    have : NeZero k := ⟨(lt_of_lt_of_le (NeZero.pos n) hk).ne'⟩
    have b := hi.trans (const_mono (by exact_mod_cast hk : (n:ℝ) ≤ k))
    obtain ⟨step,eq⟩ := @ih this
    refine ⟨(increment_succ L y x lo b).trans step,?_⟩
    rw [term_succ L y x lo b,eq,step,Nat.cast_add,Nat.cast_one]
    ring

theorem term_formula (lo : 0 ≤ x) (hi : x ≤ const n)
    (m : ℕ) (hm : n ≤ m) [NeZero m] :
    term L y x m = increment L y x n +
      n * (term L y x n - increment L y x n) / m := by
  have p := (affine_depth L y x lo hi m hm).2
  have u : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  apply mul_left_cancel₀ u
  rw [p,mul_add (m:ℝ),mul_div_cancel₀ _ u]
  ring

theorem tendsto_increment (lo : 0 ≤ x) (hi : x ≤ const n) :
    Tendsto (fun k : ℕ+ => term L y x k) atTop (𝓝 (increment L y x n)) := by
  have cast : Tendsto (fun k : ℕ+ => ((k:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have h := tendsto_const_nhds (x := increment L y x n) |>.add
    (cast.const_div_atTop (n * (term L y x n - increment L y x n)))
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop n)]
    with k hk using (term_formula L y x lo hi k hk).symm

theorem hyper_top : (hyperfilter ℕ+ : Filter ℕ+) ≤ atTop := by
  suffices Tendsto (fun k : ℕ+ => k) (hyperfilter ℕ+) atTop by
    exact Filter.tendsto_id'.mp this
  refine tendsto_atTop.2 fun m => ?_
  apply hyperfilter_le_cofinite
  change {k : ℕ+ | m ≤ k}ᶜ.Finite
  change (Ici m)ᶜ.Finite
  rw [compl_Ici]
  exact finite_Iio m

theorem pairing_eq_increment (lo : 0 ≤ x) (hi : x ≤ const n) :
    L.pairing.pair y x = increment L y x n := by
  have h : Tendsto (fun k : ℕ+ => term L y x k) (hyperfilter ℕ+)
      (𝓝 (L.pairing.pair y x)) :=
    FiltrationPairing.tendsto_ofTower x y (fun k => (L.reduction k).subspaceHom)
      (fun k => P.adicFiltration O I k)
  exact tendsto_nhds_unique h ((tendsto_increment L y x lo hi).mono_left hyper_top)

end HeightGeometry.Tower
