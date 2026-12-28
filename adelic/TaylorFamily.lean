import ProfileGeometry

/-!
# A canonical family of limit bundle filtrations

For one family of random polynomials and one upper profile,
every interlaced profile below it has a unique global filtration.
The assignment preserves inner products, sums and multiples
whenever the profiles remain in the domain. The domain consists
of functions before identification at zero distance.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration FiltrationCone
open CatZeroCone Discrete ModP DigitProfile SpectralMeasure
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F κ : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  [Fintype κ] {P : PolynomialCoords κ} {γ : κ → DigitProfile}
  {W : SampleSpace → κ → 𝓞 F} {s : ℕ ↪ 𝓞 F}

local notation "D" => {a : κ → DigitProfile // P.IsChain Interlaced a ∧ a ≤ γ}
local notation "L" => LimitBundleFiltration A
local notation "tests" c:max =>
  (fun q y b => IsLocalDegreeCondition (A := A) P c W q b y)

/-- Each allowed sum is a cone sum because the three pairings
that characterize a cone sum are linear in the second argument. -/
private theorem adds {Φ : D → L} (compact : IsCompactlySupported γ)
    (pair : ∀ a b, ⟪Φ a,Φ b⟫ = profileInner a.1 b.1)
    (a b c : D) (eq : c.1 = a.1 + b.1) : Φ c = Φ a ∔ Φ b := by
  have h (w : D) : ⟪Φ w,Φ c⟫ = ⟪Φ w,Φ a⟫ + ⟪Φ w,Φ b⟫ := by
    rw [pair,pair,pair,eq,profileInner_add_right (compact.of_le w.2.2)]
  exact eq_coneAdd_of_inner_eq_add (h c) (h a) (h b)

/-- The homogeneity of the profile pairing determines each
multiple in the target cone. -/
private theorem scales {Φ : D → L}
    (pair : ∀ a b, ⟪Φ a,Φ b⟫ = profileInner a.1 b.1)
    (a b : D) (r : ℝ≥0) (eq : b.1 = r • a.1) : Φ b = r • Φ a := by
  apply eq_of_inner_self_le
  · rw [CatZeroCone.inner_smul_right,pair,pair,eq,profileInner_smul_right]
  rw [CatZeroCone.inner_smul_left,CatZeroCone.inner_smul_left,
    CatZeroCone.inner_smul_right,pair,pair,eq,profileInner_smul_right]

/-- The family is independent of the infinite set of centres in
the hypothesis. It has the specified fibres at every centre of
full norm for the individual profile. -/
theorem taylor_family (many : ∀ j, A.HasFullNorm γ (P.chart (s j) ∘ W)) :
    ∃! Φ : D → L,
      (∀ a : D, (Φ a).MeetsConditions (tests a.1) (P.orbitDegreeBound a.1) ∧
        ‖Φ a‖ = profileNorm a.1 ∧
        ∀ v : 𝓞 F, A.HasFullNorm a.1 (P.chart v ∘ W) →
          (Φ a).fibre (v : F) = A.digitPoint a.1 (P.chart v ∘ W)) ∧
      (∀ a b, ⟪Φ a,Φ b⟫ = profileInner a.1 b.1) ∧
      (∀ a b c : D, c.1 = a.1 + b.1 → Φ c = Φ a ∔ Φ b) ∧
      ∀ (a b : D) (r : ℝ≥0), b.1 = r • a.1 → Φ b = r • Φ a := by
  have full (a : D) (i : ℕ) := (many i).of_le a.2.2
  have one (a : D) := unique_curve (full a) a.2.1
  choose Φ good using fun a => (one a).exists
  have pair (a b : D) : ⟪Φ a,Φ b⟫ = profileInner a.1 b.1 :=
    global_inner many a.2.1 b.2.1 a.2.2 b.2.2 (good a).1 (good a).2 (good b).1 (good b).2
  refine ⟨Φ,⟨?_,pair,adds (many 0).isCompactlySupported pair,scales pair⟩,?_⟩
  · intro a
    obtain ⟨h,le⟩ := good a
    exact ⟨h,taylor_norm (full a) a.2.1 h le,
      fun _ => taylor_fibre (full a) a.2.1 h le⟩
  intro Ψ other
  funext a
  exact (one a).unique ⟨(other.1 a).1,(other.1 a).2.1.le⟩ (good a)

end JetGeometry
