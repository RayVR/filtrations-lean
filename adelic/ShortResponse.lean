import AdelicResponse

/-!
# Short representatives from the arithmetic gradient

The quadratic minimum gives an exact error term. With no local
change of lattice this leaves every representative in the ball
of radius equal to the norm of the input.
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

theorem near_response [hT : IsLocalSum Λ T₀] (x : X) {ε : ℝ} (pos : 0 < ε) :
    ∃ (t : ℝ) (p : X) (c : ℝ), 0 < t ∧ RankResponse D₀ Γ(x,t) p ∧ HeightLE p c ∧
      ‖p‖^2 + dist p x^2 + 2*t*(c-T₀ p) = ‖x‖^2 ∧
      c-T₀ p + Λ*dist p x + (dist p x - t*Λ)^2/(2*t) < lipschitzHeight Λ x T₀ + ε := by
  have bad := (arithmetic_rank_value s u x (lipschitzHeight Λ x T₀ + ε)).not.mp
    (not_le.mpr (lt_add_of_pos_right _ pos))
  push Not at bad
  obtain ⟨t,ht,small⟩ := bad
  obtain ⟨p,eq,c,h,hit⟩ := arithmetic_response s u hT x ht
  have resp := (eq p).mp rfl
  refine ⟨t,p,c,ht,resp,(factorial ..).mp h,?_,?_⟩
  · linarith only [hit]
  rw [← resp.1,div_lt_iff₀ (by positivity)] at small
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
  linarith only [small,hit]

theorem short_point (Λ : ℝ≥0) (x : X) {ε : ℝ} (pos : 0 < ε) :
    ∃ (p : X) (c : ℝ), HeightLE p c ∧ ‖p‖^2 + dist p x ^ 2 ≤ ‖x‖^2 ∧
      c + Λ*dist p x < lipschitzHeight Λ x + ε := by
  have emp : test NNReal.factorial_pos ∅ (0 : HeightOneSpectrum (𝓞 F) → X) = 0 := by
    ext y
    simp [test]
  have : IsLocalSum Λ (test NNReal.factorial_pos ∅ (0 : HeightOneSpectrum (𝓞 F) → X)) := by
    rw [emp]
    infer_instance
  obtain ⟨t,p,c,ht,_,h,hit,small⟩ :=
    near_response (Λ := Λ) ∅ (0 : HeightOneSpectrum (𝓞 F) → X) x pos
  rw [emp,Pi.zero_apply,sub_zero] at hit small
  have nn : 0 ≤ c := nonneg NNReal.factorial_pos large_factorial ((factorial ..).mpr h)
  exact ⟨p,c,h,(le_add_of_nonneg_right (by positivity)).trans_eq hit,
    lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) small⟩

theorem short_family {I : Type} [Fintype I] (x : I → X) (Λ : ℝ≥0) (c d : ℝ)
    (rule : ∀ (y : I → X) (b : I → ℝ), (∀ i, HeightLE (y i) (b i)) →
      (∀ i, ‖y i‖^2 + dist (y i) (x i)^2 ≤ ‖x i‖^2) →
      c ≤ ∑ i, (b i + Λ*dist (y i) (x i)) + d) :
    c ≤ ∑ i, lipschitzHeight Λ (x i) + d := by
  have near (ε : ℝ) (pos : 0 < ε) : c ≤ ∑ i, (lipschitzHeight Λ (x i) + ε) + d := by
    choose y b h short low using fun i => short_point Λ (x i) pos
    exact (rule y b h short).trans (add_le_add_left (sum_le_sum fun i _ => (low i).le) _)
  simpa only [add_zero] using le_apply_zero near

end HeightGeometry.Rate
