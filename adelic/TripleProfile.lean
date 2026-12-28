import MarkedInterpolation
import ProjectiveDistances
import TaylorClosure

/-!
# Three fixed marks with distinct fibres on the whole line

The value profile is the first digit on (1,3/2]. Use one copy
at each of two finite marks. At infinity give the slope the
weight 3/2 on the same interval. Interpolation produces a
profile with coefficients 2 and 3/2.
-/

noncomputable section
open NumberField IsDedekindDomain ParabolicBundle LimitBundleFiltration FiltrationCone
open CatZeroCone Discrete ModP DigitProfile SpectralMeasure Filter Topology
open scoped NNReal RealInnerProductSpace Matrix nonZeroDivisors

namespace JetGeometry
variable {F I J : Type} [Field F] [NumberField F] [Fintype I] [Fintype J]
  {A : FiltrationCone F}

local notation "θ" => window 1 1 (3/2)
local notation "a" => (fun _ : Unit => θ)
local notation "L" => (Unit ⊕ Unit)
local notation "P" => linearPolynomialCoords Unit
local notation "δ" => ((3/2 : ℝ≥0))
local notation "Z" => Sum.elim (a) (0 : Unit → DigitProfile)
local notation "C" => Sum.elim (0 : Unit → DigitProfile) (δ • (a))
local notation "B" => Sum.elim ((2 : ℝ≥0) • (a)) (δ • (a))
local notation "D" => Real.log (3/2)

private theorem band_norm : profileInner (a) (a) = D := by
  rw [profileInner_eq_profileMass (fun _ => isSupportedIn_window 1 1 (3/2))]
  simp [profileMass,logMass_window (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ) ≤ 3/2)]

private theorem band_gap : (P).HasSmallGaps (Z) :=
  .linear fun b j μ pos => by
    change ((θ) j μ : ℝ) ≤ _ + μ
    rw [window_apply]
    split
    next h =>
      exact le_add_of_nonneg_of_le (by positivity) (by simpa using h.2.1.le)
    exact le_add_of_nonneg_of_le (by positivity) (by simpa using pos.le)

private theorem band_chain : ∀ k, Interlaced ((a) k) ((0 : Unit → DigitProfile) k) :=
  fun _ => ⟨zero_le,fun j μ => by simp [window_apply]⟩

private theorem band_balance : (P).IsDegreeBalancedBy (Z) (C) := by
  refine ⟨δ • θ,fun _ => 0,?_,?_⟩
  · rintro (b|b) j μ h
    · have box := (isSupportedIn_window 1 1 (3/2)).mem_box
        (show (θ) j μ ≠ 0 from h)
      simpa [window_apply,box.1,box.2] using box.2.2
    exact (h rfl).elim
  rintro ⟨b,i⟩
  change Fin 2 at i
  fin_cases i
  · change (0 : DigitProfile) = (0 + (0:ℕ) : ℝ≥0) • _
    simp
  change δ • θ = (1 + (0:ℕ) : ℝ≥0) • _
  simp

private theorem band_pair : profileInner (Z) (B) = 2 * D ∧
    profileInner (B) (B) = (25/4) * D := by
  simp only [profileInner_sumElim,profileInner_smul_left,profileInner_smul_right,band_norm]
  norm_num
  ring

private theorem band_support (b : Unit) : ((a) b).IsSupportedIn θ := isSupportedIn_window ..

private theorem band_le (k : L) : (Z) k ≤ (2:ℝ≥0) • θ := by
  cases k with
  | inl k =>
    change θ ≤ _
    rw [two_smul]
    exact le_add_of_nonneg_right zero_le
  | inr k => exact zero_le

private theorem pole_le (k : L) : (C) k ≤ (2:ℝ≥0) • θ := by
  cases k with
  | inl k => exact zero_le
  | inr k =>
    have le : δ ≤ (2 : ℝ≥0) := NNReal.coe_le_coe.mp (by norm_num)
    exact smul_le_smul_of_nonneg_right le zero_le

private theorem total_le (k : L) : (B) k ≤ (2:ℝ≥0) • θ := by
  cases k with
  | inl k => exact le_rfl
  | inr k => exact pole_le (.inr k)

private theorem band_eval {W : SampleSpace → L → 𝓞 F}
    (full : A.HasFullNorm (fun _ => θ) W)
    (p : Fin 2 → 𝓞 F) (ν : Option (Fin 2) ↪ OnePoint F)
    (int : ∀ i, ν i = (i.elim .infty (p ·) : OnePoint (𝓞 F)).map (algebraMap _ F))
    (s : 𝓞 F) :
    (hnFiltration ν (·.elim (A.digitPoint (C) W) fun i =>
      A.digitPoint (Z) ((P).chart (p i) ∘ W))).fibre (s : F) =
        A.digitPoint (B) ((P).chart s ∘ W) := by
  have big : A.HasFullNorm (fun _ => (2:ℝ≥0) • θ) W :=
    full.of_le_smul (c := 2) (fun _ => le_rfl)
  have h := marked_digit_point (v := s) (w := fun _ => 1)
    big band_le pole_le (.linear band_chain) (fun i => by rw [one_smul]; exact band_gap)
    band_balance int
  have eq : (C) + (2:ℝ≥0) • (Z) = (B) := by ext (k|k) <;> simp
  simpa [Fin.sum_univ_two,one_add_one_eq_two,eq] using h

/-- One set of three weights works for every pair of rational
points. The auxiliary curve has mutually orthogonal fibres. -/
theorem three_mark_curve (A : FiltrationCone F) (p : Fin 2 → 𝓞 F)
    (ν : Option (Fin 2) ↪ OnePoint F)
    (int : ∀ i, ν i = (i.elim .infty (p ·) : OnePoint (𝓞 F)).map (algebraMap _ F)) :
    ∃ (z : Option (Fin 2) → A) (Ω : LimitBundleFiltration A),
      (∀ i, IsCentered (z i)) ∧ ‖Ω‖^2 = D ∧
      (∀ s t, s ≠ t → ⟪Ω.fibre s,Ω.fibre t⟫ = 0) ∧
      ‖hnFiltration ν z‖^2 = (25/4) * D ∧ ⟪Ω,hnFiltration ν z⟫ = 2 * D := by
  have compact : IsCompactlySupported (fun _ : L => θ) :=
    ⟨(by norm_num : (0:ℝ)<1),fun _ => isSupportedIn_window 1 1 (3/2)⟩
  obtain ⟨W,_,full,_⟩ := exists_independent_of_eventually (DependsOnFinite.const (0 : L → 𝓞 F))
    (eventually_hasFullNorm (A := A) compact)
  obtain ⟨Ω,curve⟩ := (pencil full band_support band_chain).1.exists
  let z : Option (Fin 2) → A := fun i => i.elim (A.digitPoint (C) W) fun j =>
    A.digitPoint (Z) ((P).chart (p j) ∘ W)
  let h := hnFiltration ν z
  have size : ‖Ω‖^2 = D := by
    rw [curve.norm_eq,profileNorm_sq,profileInner_sumElim,band_norm]
    simp
  have centred (i) : IsCentered (z i) := by
    cases i <;> unfold z <;> simp only [Option.elim] <;> infer_instance
  refine ⟨z,Ω,centred,size,projective_orthogonal full band_support curve,?_⟩
  have values (s : 𝓞 F) :
      ‖h‖^2 = 25/4 * D ∧ ⟪Ω.fibre (s : F), h.fibre (s : F)⟫ = 2 * D := by
    have big : A.HasFullNorm (fun _ => (2:ℝ≥0) • θ) ((P).chart s ∘ W) :=
      (full.chart_comp _).of_le_smul (c := 2) (fun _ => le_rfl)
    rw [← h.norm_fibre (s : F)]
    have hval : h.fibre (s : F) = A.digitPoint (B) ((P).chart s ∘ W) :=
      band_eval full p ν int s
    rw [hval,curve.fibre_eq]
    exact ⟨(inner_self _).symm.trans
        ((big.inner_digitPoint_of_le total_le total_le).trans band_pair.2),
      (big.inner_digitPoint_of_le band_le total_le).trans band_pair.1⟩
  refine ⟨(values 0).1,?_⟩
  let u : ℕ ↪ OnePoint F :=
    ⟨fun n => ((n : 𝓞 F) : F),OnePoint.coe_injective.comp
      (RingOfIntegers.coe_injective.comp Nat.cast_injective)⟩
  have mem : h ∈ hnClosure A := subset_closure
    ⟨_,inferInstance,ν,z,1,(one_smul ..).symm⟩
  have lim := (closure_inner (by
    intro I _ μ y s off t le
    exact adelic_full_contact y off le) (jet_reconstruction curve u).1 mem).comp
      u.injective.tendsto_cofinite
  exact tendsto_nhds_unique (lim.congr fun n : ℕ => (values (n : 𝓞 F)).2) tendsto_const_nhds

end JetGeometry
