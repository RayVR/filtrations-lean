import TaylorRates
import ComplementaryWeights

/-!
# A finite quadratic dual for Taylor observations

The observations concern infinitely many centres. Their exact
minimum squared norm depends only on the demand vector and the
Gram matrix of the profiles. The matrix can be singular.

The numerical dual is the usual one for least norm with linear
inequalities. Here the competitors are limit bundle filtrations.
The proof neither subtracts two such filtrations nor assumes
that every competitor belongs to a common flat.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration FiltrationCone CatZeroCone
open ModP DigitProfile SpectralMeasure Discrete
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F I κ : Type} [Field F] [NumberField F] [Fintype I] [Fintype κ]
  {A : FiltrationCone F} {P : PolynomialCoords κ} {a : I → κ → DigitProfile}
  {W : SampleSpace → κ → 𝓞 F} {s : ℕ ↪ 𝓞 F} {u : I → ℕ ↪ 𝓞 F}
  {t : I → ℝ≥0} {b : I → ℝ} {Ψ : LimitBundleFiltration A}

local notation "K[" w ", " i "]" => (∑ j, (w j : ℝ)*profileInner (a j) (a i))
local notation "D[" w "]" => (∑ i, (w i : ℝ)*(2*b i-K[w,i]))

variable (many : ∀ j, A.HasFullNorm (∑ i, a i) (P.chart (s j) ∘ W))
  (chain : ∀ i, P.IsChain Interlaced (a i))
  (samples : ∀ i j, A.HasFullNorm (a i) (P.chart (u i j) ∘ W))
  (pos : ∀ i, 0 < t i) (small : ∀ i, P.HasSmallGaps (t i • a i))

include many chain samples pos small

/-- Every nonnegative vector gives a lower bound on the squared
norm of every filtration that meets the required rates. -/
theorem rate_lower_bound (hit : MeetsRates P W a u t b Ψ) (w : I → ℝ≥0) :
    D[w] ≤ ‖Ψ‖^2 := by
  obtain ⟨Ω,_,size,_,support⟩ := weighted_response (s := s) (u := u) many chain samples pos small w
  calc
    _ = 2*(∑ i, (w i : ℝ)*b i) - ‖Ω‖^2 := by
      rw [size,Finset.mul_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ‖Ψ‖^2 := by linarith [support Ψ b hit,dist_sq_eq Ψ Ω,sq_nonneg (dist Ψ Ω)]

/-- The dual maximum is attained. The filtration of the optimal
weighted profile is the unique solution of minimum norm. Its
pairings also give bounds for all other rate vectors. -/
theorem minimum_rates (zero : ∀ i, profileInner (a i) (a i) = 0 → b i ≤ 0) :
    ∃ (Ω : LimitBundleFiltration A) (w : I → ℝ≥0),
      MeetsRates P W a u t b Ω ∧
      (∀ i, b i ≤ K[w,i] ∧ (w i : ℝ)*(K[w,i]-b i) = 0) ∧
      ‖Ω‖^2 = ∑ i, (w i : ℝ)*b i ∧ ‖Ω‖^2 = D[w] ∧
      (∀ v : I → ℝ≥0, D[v] ≤ ‖Ω‖^2) ∧
      (∀ v : 𝓞 F, A.HasFullNorm (∑ i, w i • a i) (P.chart v ∘ W) →
        Ω.fibre (v : F) = A.digitPoint (∑ i, w i • a i) (P.chart v ∘ W)) ∧
      (∀ (Z : LimitBundleFiltration A) (c : I → ℝ), MeetsRates P W a u t c Z →
        ∑ i, (w i : ℝ)*c i ≤ ⟪Z,Ω⟫) ∧
      ∀ Z : LimitBundleFiltration A, MeetsRates P W a u t b Z →
        dist Z Ω^2 + ‖Ω‖^2 ≤ ‖Z‖^2 := by
  obtain ⟨w,active⟩ := complementary_weights (G := fun i j => profileInner (a i) (a j))
    (fun _ _ => profileInner_comm ..) (fun _ _ => profileInner_nonneg ..) zero
  obtain ⟨Ω,achieves,size,formula,support⟩ :=
    weighted_response (s := s) (u := u) many chain samples pos small w
  have feasible : MeetsRates P W a u t b Ω := achieves.mono fun i => (active i).1
  have value : ‖Ω‖^2 = ∑ i, (w i : ℝ)*b i := by
    rw [size]
    exact Finset.sum_congr rfl fun i _ => by linarith only [(active i).2]
  refine ⟨Ω,w,feasible,active,value,?_,rate_lower_bound (s := s) (u := u)
    many chain samples pos small feasible,formula,support,?_⟩
  · rw [size]
    exact Finset.sum_congr rfl fun i _ => by linarith only [(active i).2]
  intro Z hit
  rw [dist_sq_eq]
  linarith [support Z b hit]

/-- This criterion makes no assumption on the diagonal. A positive
demand on a zero profile violates the bound on a coordinate ray. -/
theorem rates_in_ball {R : ℝ} (nonneg : 0 ≤ R) :
    (∃ Ω : LimitBundleFiltration A, MeetsRates P W a u t b Ω ∧ ‖Ω‖ ≤ R) ↔
      ∀ w : I → ℝ≥0, D[w] ≤ R^2 := by
  classical
  constructor
  · rintro ⟨Ω,hit,le⟩ w
    exact (rate_lower_bound (s := s) (u := u) many chain samples pos small hit w).trans
      (pow_le_pow_left₀ (CatZeroCone.norm_nonneg Ω) le 2)
  intro upper
  have zero (i : I) (vanishes : profileInner (a i) (a i) = 0) : b i ≤ 0 := by
    by_contra! yes
    let x := (R^2+1)/(2*b i)
    have positive : 0 ≤ x := by unfold x; positivity
    let w : I → ℝ≥0 := Pi.single i x.toNNReal
    have bound := upper w
    have off (j : I) (ne : j ≠ i) : w j = 0 := by simp [w,ne]
    have prod : K[w,i] = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases ne : j = i
      · subst j
        rw [vanishes,mul_zero]
      simp [off j ne]
    rw [Finset.sum_eq_single i] at bound
    · rw [prod,sub_zero,show (w i : ℝ) = x by simp [w,Real.toNNReal_of_nonneg positive]] at bound
      dsimp [x] at bound
      rw [div_mul_cancel₀ _ (by positivity)] at bound
      linarith
    · intro j _ ne
      simp [off j ne]
    simp
  obtain ⟨Ω,w,hit,_,_,value,_⟩ :=
    minimum_rates (s := s) (u := u) many chain samples pos small zero
  exact ⟨Ω,hit,le_of_sq_le_sq (value.trans_le (upper w)) nonneg⟩

end JetGeometry
