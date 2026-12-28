import RankRecovery
import AdelicQuadrature

/-!
# The unique arithmetic response

The response realizes the quadratic minimum even when the
argument has infinite height. Its norm gives the envelope.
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

theorem arithmetic_response (hT : IsLocalSum Λ T₀) (x : X) (ht : 0 < t) :
    ∃ p : X, (∀ y : X, y = p ↔ RankResponse D₀ Γ(x,t) y) ∧
      ∃ a : ℝ, At q₀ p a ∧
        ‖x‖^2 - ‖p‖^2 = dist p x ^ 2 + 2*t*(a - T₀ p) := by
  obtain ⟨p,mem,hit,_,sharp⟩ := adelic_exact s u hT x ht
  have zero (k : ℕ) : Γ(x,t) k ⊥ = 0 := by simp [inner_indicator_bot]
  exact ⟨p,rank_recovery .top mem zero sharp,hit⟩

theorem arithmetic_rank_value [hT : IsLocalSum Λ T₀] (x : X) (a : ℝ) :
    a ≤ lipschitzHeight Λ x T₀ ↔
      ∀ t : ℝ, 0 < t → a ≤ (‖x‖^2 + (t*Λ)^2 - rankValue D₀ Γ(x,t)) / (2*t) := by
  rw [height_from_ranks]
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  obtain ⟨p,mem,_,_,sharp⟩ := adelic_exact s u hT x ht
  have zero (k : ℕ) : Γ(x,t) k ⊥ = 0 := by simp [inner_indicator_bot]
  rw [rank_value_eq mem zero sharp,le_div_iff₀ (by positivity)]
  exact ⟨fun bound => by linarith only [sharp _ (bound.nested zero)],
    fun le => rank_bound_of_member mem (by linarith only [le])⟩

end HeightGeometry.Rate
