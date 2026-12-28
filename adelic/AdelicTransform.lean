import AdelicRaw
import DegreeTransform

/-!
# Absolute arithmetic height from the same transform

The row with coefficient one gives exchange with error at most 1/k!.
The upper bound on height ranges over every positive parameter.
It also handles inputs for which no such bound exists.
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

variable (s : Finset (HeightOneSpectrum (𝓞 F))) (u : HeightOneSpectrum (𝓞 F) → X)
local notation "T₀" => (test NNReal.factorial_pos s u)
local notation "localAt(" k ")" => (fun i => (Nat.factorial k : ℝ≥0) • Ultralimit.out (u i) k)
local notation "Γ(" x "," t ")" => (fun (k : ℕ) (A : X.M.Sub Unit) =>
  ⟪indicator A,Ultralimit.out x k⟫ + t *
    (AdelicModel.adelicDeg (FiltrationCone.toAdelicModel X) s 0 localAt(k) A / (Nat.factorial k:ℝ)))
local notation "P(" x "," t ")" =>
  degreeSupport (Set.ofPred (fun A => IsDefinableFrom X.steps A)) Γ(x,t)
local notation "D₀" => (Set.ofPred (fun A => IsDefinableFrom X.steps A))
local notation "q₀" => (fun k : ℕ => (Nat.factorial k : ℝ≥0))
variable {t : ℝ} {Λ : ℝ≥0}

local notation "Δ" => (fun (k : ℕ) (A : X.M.Sub Unit) =>
  AdelicModel.adelicDeg (FiltrationCone.toAdelicModel X) s 0 localAt(k) A / (Nat.factorial k:ℝ))

theorem base_exchange : Degree.Exchange D₀ Δ := by
  intro ε pos
  filter_upwards [(tendsto_factorial_hyperfilter.const_div_atTop 1).eventually_le_const pos]
    with k small
  intro A ha B hb
  have law : X.adelicDeg s 0 localAt(k) A + X.adelicDeg s 0 localAt(k) B ≤
      X.adelicDeg s 0 localAt(k) (A ⊓ B) + X.adelicDeg s 0 localAt(k) (A ⊔ B) + 1 := by
    simpa using! X.slope_inequality_row ha hb (l := 0) (r := 1) (b := 0)
      (x := localAt(k)) (z := localAt(k))
      (by simp [NumberField.house]) fun i (_ : i ∈ s) => (X.lattices i).mem_reesHom_self
  have deg := div_le_div_of_nonneg_right law (Nat.cast_nonneg (α := ℝ) k.factorial)
  simp only [add_div] at deg
  exact deg.trans (add_le_add_right small _)

theorem absolute_epigraph (x : X) (b : ℝ) :
    (x,b) ∈ closure (Degree.witnesses D₀ Δ) ↔ HeightLE x (b+T₀ x) := by
  have ht : (0:ℝ) < 1 := one_pos
  have eq : (x,b) ∈ closure (Degree.witnesses D₀ (Degree.tilt Δ 0 1)) ↔
      At q₀ x ((b + (⟪x,(0 : X)⟫ + 1 * T₀ x))/1) := adelic_epigraph s u 0 ht x b
  rw [Degree.tilt_epigraph ht] at eq
  simpa only [factorial,CatZeroCone.inner_zero_right,add_zero,div_one,one_mul,zero_add] using eq

theorem absolute_from_ranks [hT : IsLocalSum Λ T₀] (x : X) (b : ℝ) :
    HeightLE x b ↔ ∀ t : ℝ, 0 < t →
      ‖x‖^2 - rankValue D₀ Γ(x,t) ≤ 2*t*(b-T₀ x) := by
  have bound (p : X) (c : ℝ) (h : (p,c) ∈ closure (Degree.witnesses D₀ Δ)) :
      -c ≤ Λ*‖p‖ := by
    have le := nonneg NNReal.factorial_pos large_factorial
      ((factorial ..).mpr ((absolute_epigraph s u p c).mp h))
    have z : T₀ 0 = 0 := by simpa using hT.map_smul 0 0
    have lip := hT.lipschitzWith.le_add_mul p 0
    rw [z,zero_add,← CatZeroCone.norm_def] at lip
    linarith only [le,lip]
  have zero (k : ℕ) : Δ k ⊥ = 0 := by simp
  have eq := Degree.epigraph_from_ranks (D := D₀)
    ValuedModule.IsDefinableFrom.top ValuedModule.IsDefinableFrom.bot
    (fun _ ha _ hb => ValuedModule.IsDefinableFrom.inf ha hb)
    (fun _ ha _ hb => ValuedModule.IsDefinableFrom.sup ha hb)
    (base_exchange s u) zero bound x (b-T₀ x)
  rw [absolute_epigraph,sub_add_cancel] at eq
  exact eq

end HeightGeometry.Rate
