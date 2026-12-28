import IndicatorHeights

/-!
# Convergence of indicators of nested subspaces

For nested indicators the squared distance is the
difference of the ranks. Their ranks increase and
have a common upper bound.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Discrete.PartitionProfile Filter Topology
  ValuedModule RankModule RealFiltration Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open IsDedekindDomain Finset
open scoped House
local notation "U" => (hyperfilter ℕ)
local notation "H(" k ")" => ((Nat.factorial k : ℝ))
open MetricLattice CompleteMetricLattice
open Multiplicity (represents_indicators)
local notation "pt(" G ")" => (ofFamily U (fun k => indicator (G k)) : X)
local notation "join(" G "," s ")" => (ofFamily U
  (fun k => indicator (Finset.sup s (fun i => G i k))) : X)

theorem indicator_inner {S T : ℕ → X.M.Sub Unit} (inc : ∀ k, S k ≤ T k) :
    ⟪pt(S),pt(T)⟫ = ‖pt(S)‖^2 := by
  have rs := represents_indicators S
  rw [← CatZeroCone.inner_self]
  refine tendsto_nhds_unique (rs.tendsto_inner (represents_indicators T))
    ((rs.tendsto_inner rs).congr fun k => ?_)
  rw [inner_indicator_indicator,inner_indicator_indicator,inf_of_le_left (inc k),inf_idem]

theorem indicator_norm_bound (S : ℕ → X.M.Sub Unit) :
    ‖pt(S)‖^2 ≤ 1 := by
  rw [← CatZeroCone.inner_self]
  have rs := represents_indicators S
  refine le_of_tendsto' (rs.tendsto_inner rs) fun k => ?_
  rw [inner_indicator_indicator,inf_idem]
  simpa [dim_top] using dim_mono (le_top (a := S k))

theorem nested_indicators (Y : ℕ → ℕ → X.M.Sub Unit) :
    ∃ y : X, Tendsto (fun n => join(Y,range n)) atTop (𝓝 y) := by
  let W (n k : ℕ) := (range n).sup (fun i => Y i k)
  let z (n : ℕ) : X := pt(W n)
  let f (n : ℕ) := ‖z n‖^2
  have diff {m n : ℕ} (le : m ≤ n) : dist (z n) (z m) ^ 2 = f n - f m := by
    have law : ⟪z m,z n⟫ = ‖z m‖^2 :=
      indicator_inner (X := X) (S := W m) (T := W n)
        fun _ => Finset.sup_mono (range_mono le)
    rw [CatZeroCone.inner_def,dist_comm] at law
    unfold f
    linarith only [law]
  have mono : Monotone f := by
    intro m n le
    exact sub_nonneg.mp ((sq_nonneg _).trans_eq (diff le))
  have bound : BddAbove (Set.range f) :=
    ⟨1,Set.forall_mem_range.mpr fun n => indicator_norm_bound (X := X) (W n)⟩
  refine cauchySeq_tendsto_of_complete (u := z) (Metric.cauchySeq_iff'.mpr ?_)
  intro ε pos
  obtain ⟨N,hN⟩ := ((tendsto_atTop_ciSup mono bound).eventually
    (lt_mem_nhds (sub_lt_self _ (sq_pos_of_pos pos)))).exists
  refine ⟨N,fun n le => ?_⟩
  have low : (⨆ i, f i) - ε^2 < f N := hN
  have small : dist (z n) (z N) ^ 2 < ε^2 := by
    rw [diff le]
    linarith only [low,le_ciSup bound n]
  exact lt_of_pow_lt_pow_left₀ 2 pos.le small

theorem height_limit {z : ℕ → X} {y : X} {b : ℝ} (lim : Tendsto z atTop (𝓝 y))
    (bound : ∀ n, HeightLE (z n) b) : HeightLE y b := by
  intro Λ
  exact le_of_tendsto' ((continuous_lipschitzHeight (Λ := Λ) (T := 0)).continuousAt.tendsto.comp lim)
    fun n => bound n Λ

theorem excess_limit {ν : ℝ} (P : BusemannPairing X ν) {z : ℕ → X} {y : X}
    (lim : Tendsto z atTop (𝓝 y)) (x : X) :
    Tendsto (fun n => P.excess (z n) x) atTop (𝓝 (P.excess y x)) := by
  have ci : Continuous (fun u : X => ⟪u,x⟫) := by fun_prop
  have cont : Continuous (fun u : X => P.excess u x) :=
    (P.continuous_pair x).sub (continuous_const.mul ci)
  exact cont.continuousAt.tendsto.comp lim

end JetGeometry
