import UniformSupport

/-!
# A uniform test with the original adelic degree

No filtration of finite arithmetic height occurs in the test.
At stage k the variables of the inequalities are single
definable subspaces. All of them must pass with the same error.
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

theorem stage_local_limit (S : ℕ → X.M.Sub Unit) :
    Tendsto (fun k : ℕ => X.lattices.pair s (indicator (S k)) localAt(k) / (k.factorial:ℝ))
      U (𝓝 (T₀ pt(S))) := by
  simp only [test,GlobalLattices.pair,RankModule.Filtration.pow_unit,sum_div,mul_div_assoc]
  refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
  simpa only [NNReal.coe_natCast] using!
    (X.lattices i).pairing.tendsto_atScales NNReal.factorial_pos
      (represents_indicators S) (u i).represents_out

theorem uniform_adelic (x p : X) {t : ℝ} (ht : 0 < t) :
    (∀ (A : ℕ → X.M.Sub Unit) (c : ℕ → ℝ) (b : ℝ), Tendsto c U (𝓝 b) →
        (∀ k, IsDefinableFrom X.steps (A k) ∧ -X.boxDeg 0 (A k) / k.factorial ≤ c k) →
          ⟪pt(A),x⟫ + t*T₀ pt(A) - t*b ≤ ⟪pt(A),p⟫) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in U, ∀ A : X.M.Sub Unit, IsDefinableFrom X.steps A →
      (⟪indicator A,x.out k⟫ - ⟪indicator A,p.out k⟫)/t +
        X.adelicDeg s 0 localAt(k) A / k.factorial ≤ ε := by
  let cost (k : ℕ) (A : X.M.Sub Unit) := -X.boxDeg 0 A / k.factorial
  let score (k : ℕ) (A : X.M.Sub Unit) :=
    (⟪indicator A,x.out k⟫ - ⟪indicator A,p.out k⟫)/t +
    X.lattices.pair s (indicator A) localAt(k) / k.factorial
  let limit (S : ℕ → X.M.Sub Unit) := (⟪pt(S),x⟫ - ⟪pt(S),p⟫)/t + T₀ pt(S)
  have trace (S : ℕ → X.M.Sub Unit) :
      Tendsto (fun k => score k (S k)) U (𝓝 (limit S)) :=
    ((((represents_indicators S).tendsto_inner x.represents_out).sub
      ((represents_indicators S).tendsto_inner p.represents_out)).div_const t).add
        (stage_local_limit s u S)
  obtain ⟨D,bound⟩ : ∃ D, ∀ A : X.M.Sub Unit, X.boxDeg 0 A ≤ D :=
    X.bddAbove_boxDeg.imp fun _ => Set.forall_mem_range.mp
  have lower (k : ℕ) (A : X.M.Sub Unit) : -D ≤ cost k A := by
    unfold cost
    rw [le_div_iff₀ (by positivity)]
    have nn : 0 ≤ D := by simpa using bound ⊥
    have one : (1:ℝ) ≤ k.factorial := by exact_mod_cast k.factorial_pos
    linarith only [bound A,mul_le_mul_of_nonneg_left one nn]
  have raw := uniform_support (fun A : X.M.Sub Unit => IsDefinableFrom X.steps A)
    ⟨⊥,.bot⟩ cost score limit trace ⟨D,lower⟩
  have left (S : ℕ → X.M.Sub Unit) (b : ℝ) :
      ⟪pt(S),x⟫ + t*T₀ pt(S) - t*b ≤ ⟪pt(S),p⟫ ↔ limit S ≤ b := by
    unfold limit
    rw [← le_sub_iff_add_le,div_le_iff₀ ht]
    constructor <;> intro h <;> linarith only [h]
  have right (k : ℕ) (A : X.M.Sub Unit) (ε : ℝ) :
      (⟪indicator A,x.out k⟫ - ⟪indicator A,p.out k⟫)/t +
        X.adelicDeg s 0 localAt(k) A / k.factorial ≤ ε ↔ score k A ≤ cost k A + ε := by
    unfold score cost AdelicModel.adelicDeg
    rw [add_div,neg_div]
    constructor <;> intro h <;> linarith only [h]
  simp_rw [left,right]
  exact raw

end HeightGeometry.Rate
