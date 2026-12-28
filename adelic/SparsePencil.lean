import WeakCoordinates
import FibreProducts
import PublicPencil
import OrthogonalParts

/-!
# One observation per centre on a nonconstant pencil

Give the first digit of each of r linear polynomials the weight
one on the interval (1,2]. At each centre take data for just one
polynomial. Different polynomials can use disjoint sequences of
centres. Omitting any subset of polynomials gives equality in the
error estimate.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration FiltrationCone CatZeroCone
open ModP DigitProfile SpectralMeasure Discrete Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {r : ℕ}
local notation "θ" => window 1 1 2
local notation "w" => (fun _ : Fin r => θ)
local notation "e[" i "]" => (Pi.single i θ : Fin r → DigitProfile)
local notation "α[" i "]" => Sum.elim e[i] (0 : Fin r → DigitProfile)
local notation "γ" => Sum.elim w (0 : Fin r → DigitProfile)
local notation "P" => linearPolynomialCoords (Fin r)

private theorem coordinate_chains :
    (∑ i : Fin r, α[i]) = γ ∧ (∀ i, (P).IsChain Interlaced α[i]) ∧
    (∀ i, (P).HasSmallGaps α[i]) ∧ (∀ k, Interlaced (w k) 0) := by
  have le (i j : Fin r) : e[i] j ≤ θ := by
    by_cases same : j = i <;> simp [same]
  have chain (a : DigitProfile) (h : a ≤ θ) : Interlaced a 0 := by
    refine ⟨zero_le,fun j μ => ?_⟩
    exact (h (j+1) μ).trans (by simp [window_apply])
  refine ⟨?_,fun i => .linear fun j => chain _ (le i j),?_,fun _ => chain θ le_rfl⟩
  · funext k
    cases k with
    | inl j => simp [Finset.sum_apply,Pi.single_apply]
    | inr j => simp [Finset.sum_apply]
  intro i
  apply PolynomialCoords.IsChain.linear
  intro j k μ pos
  change (e[i] j k μ : ℝ) ≤ ((0 : DigitProfile) k μ : ℝ) + μ
  have h : (e[i] j k μ : ℝ) ≤ (θ k μ : ℝ) := le i j k μ
  refine h.trans ?_
  rw [window_apply]
  split
  next mem => simpa using mem.2.1.le
  simp [pos.le]

private theorem coordinate_inner :
    profileInner γ γ = r*Real.log 2 ∧
    (∀ i : Fin r, profileInner γ α[i] = Real.log 2) ∧
    ∀ i j : Fin r, profileInner α[i] α[j] = if i = j then Real.log 2 else 0 := by
  obtain ⟨_,size,each⟩ := coordinate_profiles (r := r)
  refine ⟨by simpa using size,fun i => ?_,fun i j => ?_⟩
  · rw [profileInner_comm,profileInner_sumElim,profileInner_zero_left,add_zero]
    exact (each i).2
  rw [profileInner_sumElim,profileInner_zero_left,add_zero]
  by_cases same : i = j
  · subst j
    simpa using (each i).1
  rw [ite_eq_right same,profileInner]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : k = i
  · subst k
    simp [same,logInner]
  simp [h,logInner]

local notation "embed(" v ")" =>
  Function.Embedding.trans v (Function.Embedding.mk OnePoint.some OnePoint.coe_injective)
local notation "fibreAt(" X ", " s ")" =>
  LimitBundleFiltration.fibre X (OnePoint.map (algebraMap (𝓞 F) F) s)

/-- Any sequence of distinct centres for each coordinate suffices.
The samples are actual Taylor digit points. The last clause gives
the minimum norm and its unique minimizer for each subset.
For r positive the fibres at distinct integral points differ. -/
theorem sparse_pencil (A : FiltrationCone F) (u : Fin r → ℕ ↪ 𝓞 F) :
    ∃ (W : SampleSpace → Fin r ⊕ Fin r → 𝓞 F) (Ω : LimitBundleFiltration A),
      let x := fun i j => A.digitPoint α[i] ((P).chart (u i j) ∘ W)
      let B (i : Fin r) (n : ℕ) (Ψ : LimitBundleFiltration A) :=
        parabolicDegree (markedPointEmbedding (block embed(u i) n).injective)
          (fun j : Fin (n+1) => x i (n+j)) Ψ
      IsJetCurve w 0 W Ω ∧ ‖Ω‖^2 = r*Real.log 2 ∧
      (∀ s t : OnePoint (𝓞 F), s ≠ t →
        dist fibreAt(Ω,s) fibreAt(Ω,t)^2 = 2*r*Real.log 2) ∧
      (∀ i j, ‖x i j‖^2 = Real.log 2) ∧
      (∃ d : ℝ, ∀ i (n : ℕ), (n+1:ℝ)*Real.log 2 - d ≤ B i n Ω) ∧
      (∀ (Ψ : LimitBundleFiltration A) (d ε : Fin r → ℝ), Ψ.HasFiniteDegree →
        (∀ i, ∃ᶠ n : ℕ in atTop, (n+1:ℝ)*(Real.log 2-ε i) - d i ≤ B i n Ψ) →
        dist Ψ Ω^2 ≤ ‖Ψ‖^2 - ‖Ω‖^2 + 2*∑ i, ε i) ∧
      ∀ S : Finset (Fin r), ∃ Ψ : LimitBundleFiltration A, Ψ.HasFiniteDegree ∧
        ‖Ψ‖^2 = S.card*Real.log 2 ∧ dist Ψ Ω^2 = (r-(S.card:ℝ))*Real.log 2 ∧
        (∃ d : ℝ, ∀ i (n : ℕ),
          (n+1:ℝ)*(if i ∈ S then Real.log 2 else 0) - d ≤ B i n Ψ) ∧
        ∀ (Z : LimitBundleFiltration A) (d : Fin r → ℝ), Z.HasFiniteDegree →
          (∀ i ∈ S, ∃ᶠ n : ℕ in atTop, (n+1:ℝ)*Real.log 2 - d i ≤ B i n Z) →
          dist Z Ψ^2 + ‖Ψ‖^2 ≤ ‖Z‖^2 := by
  obtain ⟨W,full⟩ := full_digit_vector A (Fin r ⊕ Fin r)
  obtain ⟨total,chain,gaps,all⟩ := coordinate_chains (r := r)
  obtain ⟨size,pair,orth⟩ := coordinate_inner (r := r)
  let v : ℕ ↪ 𝓞 F := ⟨Nat.cast,Nat.cast_injective⟩
  have support : ∀ i, (w i).IsSupportedIn θ := fun _ => isSupportedIn_window 1 1 2
  obtain ⟨Ω,curve⟩ := (pencil (a := w) (c := 0) full support all).1.exists
  have charts (j : 𝓞 F) : A.HasFullNorm γ ((P).chart j ∘ W) := curve.full j
  have many (j) := charts (v j)
  have samples (i : Fin r) (j : ℕ) : A.HasFullNorm α[i] ((P).chart (u i j) ∘ W) := by
    apply (charts _).of_le
    rw [← total]
    exact Finset.single_le_sum (f := fun k : Fin r => α[k]) (fun _ _ => zero_le)
      (Finset.mem_univ i)
  have small (i : Fin r) : (P).HasSmallGaps ((1 : ℝ≥0) • α[i]) := by
    rw [one_smul]
    exact gaps i
  have base : ‖Ω‖^2 = r*Real.log 2 := by rw [curve.norm_eq,profileNorm_sq,size]
  have result := partial_taylor (s := v) (u := u) (t := fun _ => 1) many chain total
    samples (fun _ => one_pos) small
  obtain ⟨Y,meeting,ynorm,holds,estimate⟩ := result
  have whole : (P).IsChain Interlaced γ := .linear all
  have eq : Y = Ω := (unique_curve (s := v) many whole).unique
    ⟨meeting,ynorm.le⟩ ⟨curve.toMeetsConditions,curve.norm_eq.le⟩
  subst Y
  refine ⟨W,Ω,curve,base,?_,?_,?_,?_,?_⟩
  · intro s t ne
    rw [dist_sq_eq,orthogonal_pencil full support curve ne,norm_fibre,norm_fibre,base]
    ring
  · intro i j
    rw [(samples i j).norm_sq_eq,orth,ite_eq_left rfl]
  · refine ⟨(P).orbitDegreeBound γ,fun i n => ?_⟩
    simpa only [pair,mass,Fintype.card_fin,Nat.cast_add,Nat.cast_one,NNReal.coe_one,
      mul_one,one_smul] using holds i n
  · intro Ψ d ε finite hit
    apply estimate Ψ d ε finite
    intro i
    simpa only [pair,mass,Fintype.card_fin,Nat.cast_add,Nat.cast_one,NNReal.coe_one,
      mul_one,one_smul] using hit i
  intro S
  obtain ⟨Ψ,fin,count,distEq,⟨d,passed⟩,best⟩ :=
    omit_parts (s := v) (u := u) (L := fun _ => Real.log 2) (t := fun _ => 1)
      many chain total orth samples (fun _ => one_pos) small meeting ynorm.le S
  have len : ‖Ψ‖^2 = S.card*Real.log 2 := by simpa using count
  refine ⟨Ψ,fin,len,?_,⟨d,fun i n => ?_⟩,?_⟩
  · rw [distEq,base,len,sub_mul]
  · simpa only [mass,Fintype.card_fin,Nat.cast_add,Nat.cast_one,NNReal.coe_one,mul_one,one_smul]
      using passed i n
  intro Z loss finite hit
  apply le_sub_iff_add_le.mp
  have zero := best Z loss (fun _ => 0) finite
  simp only [mass,Fintype.card_fin,Nat.cast_add,Nat.cast_one,NNReal.coe_one,mul_one,one_smul,
    sub_zero,Finset.sum_const_zero,mul_zero,add_zero] at zero
  exact zero hit

end JetGeometry
