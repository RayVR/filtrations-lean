import FibreDistortion
import TaylorPairing

/-!
# The metric of two unrelated Taylor families

Two supported curves in the same cone can have different
coefficients, numbers of variables, orders and upper profiles.
The sum over integral centres of the distance lost in the fibre
is finite. In particular the distances along any infinite set
of centres determine the global distance.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration FiltrationCone CatZeroCone
open ModP DigitProfile SpectralMeasure Discrete Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F κ ι : Type} [Field F] [NumberField F] [Fintype κ] [Fintype ι]
  {A : FiltrationCone F} {P : PolynomialCoords κ} {Q : PolynomialCoords ι}
  {a : κ → DigitProfile} {b : ι → DigitProfile} {θ η : DigitProfile}
  {W : SampleSpace → κ → 𝓞 F} {V : SampleSpace → ι → 𝓞 F}
  {Ω Ψ : LimitBundleFiltration A}

local notation "T" => (fun q y r => IsLocalDegreeCondition (A := A) P a W q r y)
local notation "U" => (fun q y r => IsLocalDegreeCondition (A := A) Q b V q r y)
local notation "Δ" => P.orbitDegreeBound a

/-- A single pole pays for every integral centre. A common
positive interval of test scales works at all these centres. -/
private theorem interval_contact (full : A.HasFullNorm (fun _ => θ) W)
    (support : ∀ k, (a k).IsSupportedIn θ) (chain : P.IsChain Interlaced a)
    (meets : Ω.MeetsConditions T Δ) (norm : ‖Ω‖ = profileNorm a) :
    ∃ (u : A) (c : ℝ) (r : ℝ≥0), T .infty u c ∧ Δ + ⟪Ω,const u⟫ ≤ c ∧ 0 < r ∧
      ∀ t ≤ r, ∀ s : 𝓞 F, T s (t • Ω.fibre (s : F)) (t * ‖Ω‖^2) := by
  obtain ⟨degree,u,c,pole,pays⟩ := supported_pole_contact full support chain meets norm
  obtain ⟨r,pos,small⟩ := exists_smul_le (full.of_isSupportedIn support).isCompactlySupported
  refine ⟨u,c,r,pole,pays,pos,fun t le s => ?_⟩
  have gap : P.HasSmallGaps (t • a) := by
    intro i j μ h
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have dom : t • a ≤ r • a := smul_le_smul_of_nonneg_right le zero_le
    exact le_trans (show ((t • a) _ j μ : ℝ) ≤ ((r • a) _ j μ : ℝ) from dom _ j μ)
      (small _ j μ h)
  have site : A.HasFullNorm a (P.chart s ∘ W) := (full.chart_comp _).of_isSupportedIn support
  have value : Ω.fibre (s : F) = A.digitPoint a (P.chart s ∘ W) :=
    all_fibres (s := .some s) meets norm.le degree site
  rw [value,norm]
  exact taylor_test site gap

local notation "D" s:max => dist (Ω.fibre (s : F)) (Ψ.fibre (s : F))

/-- No joint norm hypothesis connects the two polynomial systems. -/
theorem taylor_distance (full : A.HasFullNorm (fun _ => θ) W)
    (other : A.HasFullNorm (fun _ => η) V)
    (support : ∀ k, (a k).IsSupportedIn θ) (support' : ∀ j, (b j).IsSupportedIn η)
    (chain : P.IsChain Interlaced a) (chain' : Q.IsChain Interlaced b)
    (left : Ω.MeetsConditions T Δ) (right : Ψ.MeetsConditions U (Q.orbitDegreeBound b))
    (norm : ‖Ω‖ = profileNorm a) (norm' : ‖Ψ‖ = profileNorm b) :
    Summable (fun s : 𝓞 F => dist Ω Ψ - D s) ∧
    Tendsto (fun s : 𝓞 F => D s) cofinite (𝓝 (dist Ω Ψ)) ∧
    ((∃ᶠ s : 𝓞 F in cofinite, Ω.fibre (s : F) = Ψ.fibre (s : F)) ↔ Ω = Ψ) := by
  obtain ⟨u,c,p,pole,pays,hp,h⟩ := interval_contact full support chain left norm
  obtain ⟨v,d,q,pole',pays',hq,k⟩ := interval_contact other support' chain' right norm'
  let t := min p q
  have pos : 0 < t := lt_min hp hq
  have weighted := (fibre_distance_sum (w := fun _ => t) left right pole pole' pays pays'
    (h _ (min_le_left p q)) (k _ (min_le_right p q))).1
  have nz : (t : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  have sum : Summable (fun s : 𝓞 F => dist Ω Ψ - D s) := by
    simpa only [inv_mul_cancel_left₀ nz] using weighted.mul_left (t : ℝ)⁻¹
  have lim : Tendsto (fun s : 𝓞 F => D s) cofinite (𝓝 (dist Ω Ψ)) := by
    simpa using sum.tendsto_cofinite_zero.const_sub (dist Ω Ψ)
  refine ⟨sum,lim,fun eq => dist_eq_zero.mp ?_,fun eq => ?_⟩
  · exact tendsto_nhds_unique_of_frequently_eq lim tendsto_const_nhds
      (eq.mono fun s hs => dist_eq_zero.mpr hs)
  · subst Ψ
    exact (Eventually.of_forall fun _ => rfl).frequently

end JetGeometry
