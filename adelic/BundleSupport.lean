import BundleGrid

/-!
# Support of the regular part of a bundle filtration

An inequality against every moving indicator gives an inequality
against the regular part of every bundle filtration of finite degree.
The converse uses the fact that every indicator is regular.
-/

noncomputable section
open ParabolicBundle RankModule WeightCone BundleFiltration LimitBundleFiltration
  CatZeroCone CatZeroCone.Ultralimit Filter Topology Finset RealFiltration MetricLattice
  JetGeometry
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Layers

variable {K : Type} [Field K] [Infinite K] {M : RankModule K}

local notation "W" => Ultrapower M.Filtration
local notation "B" => LimitBundleFiltration W
local notation "U" => (hyperfilter ℕ)
local notation "allB" => (ofConst U (indicator (⊤ : Subbundle M)) : B)
local notation "pt(" S ")" => (ofFamily U (fun k => indicator (S k)) : B)
local notation "level(" z "," R "," j ")" =>
  (ofFamily U (fun k => indicator (RealFiltration.step (z k) ((j : ℕ) + (1:ℝ) - (R : ℕ)))) : B)

theorem projected_indicator {L : Type*} [CompleteMetricLattice L] (S : ℕ → L) :
    let p := (ofFamily U (fun k => indicator (S k)) : Ultrapower (RealFiltration L))
    boundedPart p = p := by
  intro p
  apply (boundedPart_eq_iff p).mpr
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have high : p ≤ ofConst U (RealFiltration.const (n:ℝ)) :=
    (rep_indicator S).le (.const _) fun k =>
      ((Rate.binary_jumps (S k)).mono hn).isBounded.2
  have low : ofConst U (RealFiltration.const (-(n:ℝ))) ≤ p :=
    (Represents.const _).le (rep_indicator S) fun k =>
      ((Rate.binary_jumps (S k)).mono hn).isBounded.1
  simp [Ultralimit.truncate,inf_eq_left.mpr high,sup_eq_left.mpr low]

theorem regular_support {T : B → ℝ} (cont : Continuous T)
    (hom : ∀ (s : ℝ≥0) (p : B), T (s • p) = s * T p)
    (layers : ∀ {N : ℕ} {v : ℕ → BundleFiltration M} {p : B}, Represents v p →
      (∀ k, (v k).HasIntegerJumps N) →
      T p + N * T allB = ∑ i ∈ range (2*N), T level(v,N,i))
    (top : T allB = 0) :
    (∀ (S : ℕ → Subbundle M) (d : ℝ), (∀ k, S k ∈ Subbundle.finiteDegree M) →
      Tendsto (fun k => (S k).quotientDegree / scale W k) U (𝓝 d) → T pt(S) ≤ d) ↔
    (∀ (p : B) (d : ℝ), p.DegreeLE d → T (boundedPart p) ≤ d) := by
  constructor
  · intro single p d h
    refine le_of_tendsto ((cont.tendsto _).comp (tendsto_boundedPart p))
      (.of_forall fun r => ?_)
    change T (p.truncate r) ≤ d
    by_contra! bad
    obtain ⟨δ,hd,near⟩ := Metric.eventually_nhds_iff.mp
      ((cont.tendsto (p.truncate r)).eventually_const_lt bad)
    have small := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    obtain ⟨m,hm,hs⟩ := ((eventually_gt_atTop (0:ℕ)).and (small.eventually_lt_const hd)).exists
    obtain ⟨v,z,rep,jumps,dst,b,ok,le⟩ := round_bundle h r m
    have close : dist ((m:ℝ≥0)⁻¹ • z) (p.truncate r) < δ := by
      have ne : (m:ℝ≥0) ≠ 0 := by positivity
      change (m:ℝ)⁻¹ < δ at hs
      rw [dist_comm,← inv_smul_smul₀ ne (p.truncate r),dist_smul_smul,NNReal.coe_inv,
        NNReal.coe_natCast]
      exact (mul_le_of_le_one_right (by positivity) dst).trans_lt hs
    have cmp : d < T ((m:ℝ≥0)⁻¹ • z) := near close
    have law := layers rep jumps
    rw [top,mul_zero,add_zero] at law
    have bound : T z ≤ m*d := law.le.trans
      ((sum_le_sum fun i hi => single _ _ (ok i hi).1 (ok i hi).2).trans le)
    rw [hom,NNReal.coe_inv,NNReal.coe_natCast,← div_eq_inv_mul,lt_div_iff₀' (by positivity)] at cmp
    exact cmp.not_ge bound
  intro all S d fin hd
  simpa only [projected_indicator S] using all _ _ (degree_indicator S fin hd)

theorem local_degree_layers {R : ℕ} {w : ℕ → BundleFiltration M} {Ω : B}
    (rep : Represents w Ω) (hw : ∀ k, (w k).HasIntegerJumps R)
    (s : OnePoint K) (z : W) :
    localParabolicDegree s z Ω + R * localParabolicDegree s z allB =
      ∑ i ∈ range (2*R), localParabolicDegree s z level(w,R,i) := by
  unfold localParabolicDegree
  exact local_layers _ _ rep hw _

end HeightGeometry.Layers
