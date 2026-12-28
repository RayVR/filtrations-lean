import TaylorFamily

/-!
# Additivity for a finite decomposition of a Taylor profile

Each part must be interlaced. The supports of the parts may
overlap. A lower bound for each pairing with a fixed filtration
then gives a lower bound for the pairing with the whole curve.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration FiltrationCone CatZeroCone
open ModP DigitProfile SpectralMeasure Discrete
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F I κ : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}
  {P : PolynomialCoords κ} {a : I → κ → DigitProfile} {γ : κ → DigitProfile}

omit [Fintype κ] in
/-- Interlacing is closed under any finite sum. -/
theorem interlaced_sum (chain : ∀ i, P.IsChain Interlaced (a i)) (S : Finset I) :
    P.IsChain Interlaced (∑ i ∈ S, a i) := by
  induction S using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty]
    exact fun _ => ⟨le_rfl,fun _ _ => le_rfl⟩
  | cons i S hi ih =>
    rw [Finset.sum_cons]
    intro k
    exact ⟨add_le_add (chain i k).le (ih k).le,
      fun j μ => add_le_add ((chain i k).succ_le j μ) ((ih k).succ_le j μ)⟩

variable [Fintype I] {W : SampleSpace → κ → 𝓞 F} {s : ℕ ↪ 𝓞 F}
  {Ω : LimitBundleFiltration A} {Y : I → LimitBundleFiltration A}

local notation "D" => {u : κ → DigitProfile // P.IsChain Interlaced u ∧ u ≤ γ}
local notation "tests" c:max =>
  (fun q y b => IsLocalDegreeCondition (A := A) P c W q b y)

/-- The parts construct the same filtration even if their own
interpolation formulas used different sequences of centres. -/
theorem taylor_parts (many : ∀ j, A.HasFullNorm γ (P.chart (s j) ∘ W))
    (chain : ∀ i, P.IsChain Interlaced (a i)) (total : ∑ i, a i = γ)
    (whole : Ω.MeetsConditions (tests γ) (P.orbitDegreeBound γ)) (norm : ‖Ω‖ ≤ profileNorm γ)
    (parts : ∀ i, (Y i).MeetsConditions (tests (a i)) (P.orbitDegreeBound (a i)))
    (size : ∀ i, ‖Y i‖ ≤ profileNorm (a i)) :
    coneSum Finset.univ Y = Ω := by
  obtain ⟨Φ,prop,_⟩ := taylor_family many
  have le (S : Finset I) : ∑ i ∈ S, a i ≤ γ := by
    rw [← total]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => zero_le)
  let u (S : Finset I) : D := ⟨_,interlaced_sum chain S,le S⟩
  have sum (S : Finset I) : coneSum S Y = Φ (u S) := by
    refine coneSum_induction_on (P := fun L z => z = Φ (u L)) S ?_ ?_
    · have h := (prop.1 (u ∅)).2.1
      symm
      apply CatZeroCone.norm_eq_zero.mp
      simpa [u,profileNorm] using h
    intro i _ L hi z ih
    have under : a i ≤ γ := by simpa using le {i}
    let v : D := ⟨a i,chain i,under⟩
    have eq : Y i = Φ v :=
      (unique_curve (fun j => (many j).of_le under) (chain i)).unique
        ⟨parts i,size i⟩ ⟨(prop.1 v).1,(prop.1 v).2.1.le⟩
    rw [eq,ih]
    exact (prop.2.2.1 v (u L) (u _) (Finset.sum_cons hi)).symm
  rw [sum]
  have eq : (u Finset.univ).1 = γ := total
  have c := (u Finset.univ).2.1
  have v := (prop.1 (u Finset.univ)).1
  have h := (prop.1 (u Finset.univ)).2.1
  rw [eq] at c v h
  exact (unique_curve many c).unique ⟨v,h.le⟩ ⟨whole,norm⟩

end JetGeometry
