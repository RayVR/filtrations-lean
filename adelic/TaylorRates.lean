import PartialTaylor

/-!
# Responses of weighted Taylor profiles

Each observation is a lower bound on a parabolic degree. Distinct
profiles can use disjoint centres and different sample sizes. For
each nonnegative linear combination of the profiles, its row of
the Gram matrix gives achievable rates and a lower bound on the
pairing of every competing filtration with the constructed curve.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration FiltrationCone CatZeroCone
open ModP DigitProfile SpectralMeasure Discrete Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F I κ : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}

/-- At rate bᵢ, samples n through 2n have parabolic degree at least
(n+1)tᵢ bᵢ minus a fixed loss, for arbitrarily large n. The loss
and the subsequence can depend on the profile. -/
def MeetsRates (P : PolynomialCoords κ) (W : SampleSpace → κ → 𝓞 F)
    (a : I → κ → DigitProfile) (u : I → ℕ ↪ 𝓞 F) (t : I → ℝ≥0)
    (b : I → ℝ) (Ψ : LimitBundleFiltration A) : Prop :=
  Ψ.HasFiniteDegree ∧ ∃ d : I → ℝ, ∀ i, ∃ᶠ n in atTop,
    mass (t i) n * b i - d i ≤
      parabolicDegree (markedPointEmbedding
        (block ((u i).trans (Function.Embedding.mk OnePoint.some OnePoint.coe_injective)) n).injective)
        (fun j : Fin (n+1) => t i • A.digitPoint (a i) (P.chart (u i (n+j)) ∘ W)) Ψ

variable {P : PolynomialCoords κ} {a : I → κ → DigitProfile} {W : SampleSpace → κ → 𝓞 F}
  {s : ℕ ↪ 𝓞 F} {u : I → ℕ ↪ 𝓞 F} {t : I → ℝ≥0}
  {b c : I → ℝ} {Ψ : LimitBundleFiltration A}

theorem MeetsRates.mono (h : MeetsRates P W a u t b Ψ) (le : c ≤ b) :
    MeetsRates P W a u t c Ψ := by
  obtain ⟨fin,d,hit⟩ := h
  refine ⟨fin,d,fun i => (hit i).mono fun n hn => le_trans ?_ hn⟩
  exact sub_le_sub (mul_le_mul_of_nonneg_left (le i) (by unfold mass; positivity)) le_rfl

local notation "tests" c:max =>
  (fun q y b => IsLocalDegreeCondition (A := A) P c W q b y)

/-- A rate for one part bounds the global inner product with its
Taylor filtration. -/
theorem MeetsRates.pairing (h : MeetsRates P W a u t b Ψ) (i : I)
    {Ω : LimitBundleFiltration A}
    (samples : ∀ j, A.HasFullNorm (a i) (P.chart (u i j) ∘ W)) (pos : 0 < t i)
    (small : P.HasSmallGaps (t i • a i))
    (meets : Ω.MeetsConditions (tests (a i)) (P.orbitDegreeBound (a i)))
    (size : ‖Ω‖ ≤ profileNorm (a i)) : b i ≤ ⟪Ψ,Ω⟫ := by
  let p := (u i).trans (Function.Embedding.mk OnePoint.some OnePoint.coe_injective)
  let x (j : ℕ) := A.digitPoint (a i) (P.chart (u i j) ∘ W)
  have ok (j : ℕ) : (tests (a i)) (p j) (t i • x j) (t i * profileNorm (a i)^2) :=
    taylor_test (samples j) small
  obtain ⟨finite,d,hit⟩ := h
  have lim := recover pos (fun j => (samples j).norm_eq) ok meets size
  exact sample_pairing pos lim finite (hit i)

variable [Fintype I]

/-- The common norm hypothesis extends to any nonnegative finite
combination. The upper profile can depend on the coefficients. -/
private theorem full_combination {V : SampleSpace → κ → 𝓞 F}
    (full : A.HasFullNorm (∑ i, a i) V) (w : I → ℝ≥0) :
    A.HasFullNorm ((∑ i, a i) + ∑ i, w i • a i) V := by
  have le : (∑ i, w i • a i) ≤ (∑ i, w i) • ∑ i, a i := by
    rw [Finset.sum_smul]
    exact Finset.sum_le_sum fun i hi => smul_le_smul_of_nonneg_left
      (Finset.single_le_sum (f := a) (fun _ _ => zero_le) hi) zero_le
  apply full.of_le_smul (c := 1+∑ i, w i)
  intro k
  change ((∑ i, a i) + ∑ i, w i • a i) k ≤ ((1+∑ i, w i) • ∑ i, a i) k
  rw [add_smul,one_smul]
  exact add_le_add le_rfl (le k)

local notation "K[" w ", " i "]" => (∑ j, (w j : ℝ)*profileInner (a j) (a i))

/-- The filtration of the weighted sum realizes the predicted rates.
It gives a supporting inequality for all other feasible rates. -/
theorem weighted_response (many : ∀ j, A.HasFullNorm (∑ i, a i) (P.chart (s j) ∘ W))
    (chain : ∀ i, P.IsChain Interlaced (a i))
    (samples : ∀ i j, A.HasFullNorm (a i) (P.chart (u i j) ∘ W))
    (pos : ∀ i, 0 < t i) (small : ∀ i, P.HasSmallGaps (t i • a i)) (w : I → ℝ≥0) :
    ∃ Ω : LimitBundleFiltration A,
      MeetsRates P W a u t (fun i => K[w,i]) Ω ∧
      ‖Ω‖^2 = ∑ i, (w i : ℝ)*K[w,i] ∧
      (∀ v : 𝓞 F, A.HasFullNorm (∑ i, w i • a i) (P.chart v ∘ W) →
        Ω.fibre (v : F) = A.digitPoint (∑ i, w i • a i) (P.chart v ∘ W)) ∧
      ∀ (Ψ : LimitBundleFiltration A) (c : I → ℝ), MeetsRates P W a u t c Ψ →
        ∑ i, (w i : ℝ)*c i ≤ ⟪Ψ,Ω⟫ := by
  let v (i : I) := w i • a i
  let g := ∑ i, v i
  let D := (∑ i, a i) + g
  have full (j : ℕ) : A.HasFullNorm D (P.chart (s j) ∘ W) := full_combination (many j) w
  have le : g ≤ D := by simp [D]
  have base (i : I) : a i ≤ D :=
    (Finset.single_le_sum (f := a) (fun _ _ => zero_le) (Finset.mem_univ i)).trans
      (show (∑ i, a i) ≤ D by simp [D])
  have under (i : I) : v i ≤ D :=
    (Finset.single_le_sum (f := v) (fun _ _ => zero_le) (Finset.mem_univ i)).trans le
  have inter (i : I) : P.IsChain Interlaced (v i) := fun k => (chain i k).smul _
  let U := {c : κ → DigitProfile // P.IsChain Interlaced c ∧ c ≤ D}
  let X (i : I) : U := ⟨a i,chain i,base i⟩
  let Y (i : I) : U := ⟨v i,inter i,under i⟩
  let Z : U := ⟨g,interlaced_sum inter Finset.univ,le⟩
  obtain ⟨Φ,h,_⟩ := taylor_family (s := s) full
  have ht := (h.1 Z).1
  have norm : ‖Φ Z‖ = profileNorm g := (h.1 Z).2.1
  have sum : coneSum Finset.univ (fun i => Φ (Y i)) = Φ Z :=
    taylor_parts (s := s) (fun j => (full j).of_le le) inter rfl ht norm.le
      (fun i => (h.1 (Y i)).1) (fun i => (h.1 (Y i)).2.1.le)
  have compact := (full 0).isCompactlySupported.of_le le
  have row (i) : profileInner g (a i) = K[w,i] := by
    rw [profileInner_sum_left compact]
    simp only [v,profileInner_smul_left]
  refine ⟨Φ Z,⟨ht.finite,fun _ => P.orbitDegreeBound g,?_⟩,?_,(h.1 Z).2.2,?_⟩
  · intro i
    apply Eventually.frequently
    refine Eventually.of_forall fun n => ?_
    dsimp only
    rw [← row i]
    exact sample_contact (v := u i) ht (samples i) (small i) n
  · rw [norm,profileNorm_sq,profileInner_sum_left compact]
    apply Finset.sum_congr rfl
    intro i _
    change profileInner (w i • a i) g = _
    rw [profileInner_smul_left,profileInner_comm,row]
  intro Ψ c competitor
  rw [← sum]
  refine le_trans ?_ (sum_inner_le_inner_coneSum ..)
  refine Finset.sum_le_sum fun i _ => ?_
  have eq : Φ (Y i) = w i • Φ (X i) := h.2.2.2 (X i) (Y i) (w i) rfl
  rw [eq,CatZeroCone.inner_smul_right]
  exact mul_le_mul_of_nonneg_left (competitor.pairing i (samples i) (pos i)
    (small i) (h.1 (X i)).1 (h.1 (X i)).2.1.le) (w i).coe_nonneg

end JetGeometry
