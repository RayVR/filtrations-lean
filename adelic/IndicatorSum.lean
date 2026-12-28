import ClosedExchange

/-!
# The inverse test on two indicators

The sum has just two nonconstant levels. The lower level is the
sum of the two subspaces. The upper one is their intersection.
Consequently the test on sums contains the full subspace inequality.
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

private theorem two_steps {L : Type*} [CompleteMetricLattice L] (A B : L) :
    let z := indicator A ∔ indicator B
    z.HasIntegerJumps 2 ∧ z.step (-1) = ⊤ ∧ z.step 0 = ⊤ ∧
      z.step 1 = A ⊔ B ∧ z.step 2 = A ⊓ B := by
  rw [indicator_coneAdd_indicator]
  refine ⟨((binary_jumps _).mono (by decide : 1 ≤ 2)).sup ?_,?_⟩
  · simpa using (binary_jumps (A ⊓ B)).natCast_smul 2
  norm_num [step_sup,step_smul two_ne_zero,step_indicator]

private theorem indicator_levels (S V : ℕ → X.M.Sub Unit) :
    let w k := indicator (S k) ∔ indicator (V k)
    level(w,2,0) = allX ∧ level(w,2,1) = allX ∧
      level(w,2,2) = pt(S) ⊔ pt(V) ∧ level(w,2,3) = pt(S) ⊓ pt(V) := by
  intro u
  rw [indicator_sup,indicator_inf]
  have facts k := two_steps (S k) (V k)
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    unfold u
    norm_num [ofConst]
  · exact congrArg (ofFamily U) (funext fun k => congrArg indicator (facts k).2.1)
  · exact congrArg (ofFamily U) (funext fun k => congrArg indicator (facts k).2.2.1)
  · exact congrArg (ofFamily U) (funext fun k => congrArg indicator (facts k).2.2.2.1)
  · exact congrArg (ofFamily U) (funext fun k => congrArg indicator (facts k).2.2.2.2)

include layers in
theorem value_indicator_sum (S V : ℕ → X.M.Sub Unit) :
    T (pt(S) ∔ pt(V)) = T (pt(S) ⊔ pt(V)) + T (pt(S) ⊓ pt(V)) := by
  have h := layers ((represents_indicators S).coneAdd (represents_indicators V))
    fun k => (two_steps (S k) (V k)).1
  obtain ⟨c,d,u,v⟩ := indicator_levels S V
  simp only [Nat.reduceMul,sum_range_succ,sum_range_zero] at h
  rw [c,d,u,v,Nat.cast_ofNat] at h
  linarith only [h]

include hq large in
theorem split_indicator_sum (S V : ℕ → X.M.Sub Unit) (h : At q (pt(S) ∔ pt(V)) a) :
    ∃ e f : ℝ, At q (pt(S) ⊓ pt(V)) e ∧ At q (pt(S) ⊔ pt(V)) f ∧ e+f ≤ a := by
  obtain ⟨d,ok,le⟩ := (layer_height hq large
    ((represents_indicators S).coneAdd (represents_indicators V))
    (fun k => (two_steps (S k) (V k)).1)).mp h
  obtain ⟨_,_,u,v⟩ := indicator_levels S V
  refine ⟨d 3,d 2,v ▸ ok 3 (by decide),u ▸ ok 2 (by decide),?_⟩
  norm_num only [Nat.reduceMul,sum_range_succ,sum_range_zero] at le
  linarith only [le,nonneg hq large (ok 0 (by decide)),nonneg hq large (ok 1 (by decide))]

include layers hq large in
theorem subspaces_from_sum (add : ∀ (u v : X) (c d : ℝ), At q u c → At q v d →
      At q (u ∔ v) (c + d - T u - T v + T (u ∔ v))) :
    ∀ (S V : ℕ → X.M.Sub Unit) (c d : ℝ),
      At q pt(S) c → At q pt(V) d → ∃ e f : ℝ,
        At q (pt(S) ⊓ pt(V)) e ∧ At q (pt(S) ⊔ pt(V)) f ∧
        e + f + submodularGap T pt(S) pt(V) ≤ c + d := by
  intro S V c d l r
  obtain ⟨e,f,lo,hi,le⟩ := split_indicator_sum hq large S V (add _ _ _ _ l r)
  rw [value_indicator_sum layers] at le
  exact ⟨e,f,lo,hi,by unfold submodularGap; linarith only [le]⟩

end HeightGeometry.Rate
