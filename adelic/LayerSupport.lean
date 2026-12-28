import LayerPairing

/-!
# Testing a height bound on subspaces

A supporting inequality for the entire closed height cone is
equivalent to a mean condition and tests on single subspaces.
The tests can use the original box degrees.
-/

noncomputable section
open NumberField IsDedekindDomain CatZeroCone CatZeroCone.Ultralimit FiltrationCone
  Filter Topology Finset RealFiltration ValuedModule MetricLattice
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Rate

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {q : ℕ → ℝ≥0} {x y : X} {a b : ℝ}
  {w : ℕ → X.M.Filtration} {R : ℕ}

open Multiplicity (represents_indicators)
local notation "U" => (hyperfilter ℕ)
local notation "C(" r ")" => (ofConst U (RealFiltration.const r) : X)
local notation "pt(" S ")" => (ofFamily U (fun k => indicator (S k)) : X)
local notation "level(" z "," R "," j ")" =>
  (ofFamily U (fun k => indicator (RealFiltration.step (z k) ((j : ℕ) + (1:ℝ) - (R : ℕ)))) : X)


local notation "allX" => (ofConst U (indicator (⊤ : X.M.Sub Unit)) : X)
variable {T : X → ℝ}
  (cont : Continuous T)
  (hom : ∀ (s : ℝ≥0) (p : X), T (s • p) = s * T p)
  (layers : ∀ {N : ℕ} {v : ℕ → X.M.Filtration} {p : X}, Represents v p →
    (∀ k, (v k).HasIntegerJumps N) →
    T p + N * T (ofConst (hyperfilter ℕ) (indicator (⊤ : X.M.Sub Unit))) =
      ∑ i ∈ range (2*N), T (ofFamily (hyperfilter ℕ)
        (fun k => indicator ((v k).step ((i:ℝ)+1-N)))))

variable (hq : ∀ k, 0 < q k) (large : Tendsto q U atTop)

theorem test_layers (s : Finset (HeightOneSpectrum (𝓞 F))) (u : HeightOneSpectrum (𝓞 F) → X)
    (rep : Represents w x) (hw : ∀ k, (w k).HasIntegerJumps R) :
    test hq s u x + R * test hq s u allX =
      ∑ i ∈ range (2*R), test hq s u level(w,R,i) := by
  unfold test
  rw [Finset.mul_sum,← sum_add_distrib,sum_comm (s := range (2*R))]
  refine sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum,← Layers.local_layers _ _ rep hw, mul_add,mul_left_comm]

include cont hom layers hq large in
theorem support_of_binary (top : T allX = 0)
    (single : ∀ (S : ℕ → X.M.Sub Unit) (d : ℝ), At q pt(S) d → T pt(S) ≤ d)
    (h : At q x a) : T x ≤ a := by
  by_contra! bad
  obtain ⟨b,hb,lt⟩ := exists_between bad
  obtain ⟨δ,hd,near⟩ := Metric.eventually_nhds_iff.mp ((cont.tendsto x).eventually_const_lt lt)
  let ε := min δ (b-a)
  have he : 0 < ε := lt_min hd (sub_pos.mpr hb)
  obtain ⟨m,hm,N,v,z,rep,jumps,cost,dist⟩ := (fine_grids hq h he).exists
  have cmp : b < T ((m:ℝ≥0)⁻¹ • z) := near ((dist_comm _ x).trans_lt (dist.trans_le (min_le_left _ _)))
  obtain ⟨d,ok,le⟩ := (layer_height hq large rep jumps).mp cost
  have law := layers rep jumps
  rw [top,mul_zero,add_zero] at law
  have bound : T z ≤ m*(a+ε) := law.le.trans
    ((sum_le_sum fun i hi => single _ _ (ok i hi)).trans le)
  rw [hom,NNReal.coe_inv,NNReal.coe_natCast,← div_eq_inv_mul,lt_div_iff₀' (by positivity)] at cmp
  exact cmp.not_ge (bound.trans (mul_le_mul_of_nonneg_left
    (show a+ε ≤ b by linarith [show ε ≤ b-a from min_le_right _ _]) (Nat.cast_nonneg _)))

include cont hom layers hq large in
theorem support_test (top : T allX = 0) :
    (∀ (p : X) (a : ℝ), At q p a → T p ≤ a) ↔
      ∀ (A : ℕ → X.M.Sub Unit) (c : ℕ → ℝ) (b : ℝ), Tendsto c U (𝓝 b) →
        (∀ k, IsDefinableFrom X.steps (A k) ∧ -X.boxDeg 0 (A k) / q k ≤ c k) →
          T pt(A) ≤ b := by
  constructor
  · intro all A c b lim h
    exact all _ _ ((binary_degree hq large _ _).mpr
      ⟨A,c,by simp,lim,h⟩)
  intro single p a h
  refine support_of_binary cont hom layers hq large top (fun S b hb => ?_) h
  obtain ⟨A,c,d,lim,ok⟩ := (binary_degree hq large _ _).mp hb
  have near : dist pt(A) pt(S) = 0 :=
    tendsto_nhds_unique ((represents_indicators A).tendsto_dist (represents_indicators S))
      (by simpa only [dist_indicator_indicator,Real.sqrt_zero] using d.sqrt)
  rw [← dist_eq_zero.mp near]
  exact single A c b lim ok

end HeightGeometry.Rate
