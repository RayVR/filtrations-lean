import TaylorCurve

/-!
# Inner products of global Taylor filtrations

On any common infinite set of full-norm centres, the profile
inner product determines the inner product of two reconstructed
filtrations. The proof compares means on the same finite sets.
The direction from finite sets to the global filtration needs no
balancing point at infinity.
-/

noncomputable section
open NumberField Filter Topology ParabolicBundle LimitBundleFiltration
open FiltrationCone CatZeroCone Discrete ModP DigitProfile SpectralMeasure
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω Ψ : LimitBundleFiltration A}

/-- A uniform distance bound on two sets of data over the same
points passes to the limits of their means. -/
theorem compare_means {q : ℕ ↪ OnePoint (𝓞 F)} {x y : ℕ → A} {t : ℝ≥0}
    (pos : 0 < t) (left : Tendsto (mean q x t) atTop (𝓝 Ω))
    (right : Tendsto (mean q y t) atTop (𝓝 Ψ)) {D : ℝ}
    (bound : ∀ i, dist (x i) (y i) ≤ D) : dist Ω Ψ ≤ D := by
  refine le_of_tendsto' (left.dist right) fun n => ?_
  have h (i : Fin (n+1)) : dist (t • x (n+i)) (t • y (n+i)) ≤ t*D := by
    rw [dist_smul_smul]
    exact mul_le_mul_of_nonneg_left (bound _) t.coe_nonneg
  unfold mean meanHNFiltration
  rw [dist_smul_smul]
  grw [dist_hnFiltration_le,h]
  simp [field]

variable {κ : Type} [Fintype κ] {P : PolynomialCoords κ}
  {a b γ : κ → DigitProfile} {s : ℕ ↪ 𝓞 F} {W : SampleSpace → κ → 𝓞 F}

local notation "points" => (s.trans (Function.Embedding.mk OnePoint.some OnePoint.coe_injective))
local notation "jet" c:max i:max => A.digitPoint c (P.chart (s i) ∘ W)
local notation "tests" c:max =>
  (fun q y b' => IsLocalDegreeCondition (A := A) P c W q b' y)
local notation "cost" c:max => P.orbitDegreeBound c

private theorem uniform_gaps (P : PolynomialCoords κ) (compact : IsCompactlySupported γ) :
    ∃ t > (0 : ℝ≥0), ∀ a ≤ γ, P.HasSmallGaps (t • a) := by
  obtain ⟨t,pos,bound⟩ := exists_smul_le compact
  refine ⟨t,pos,fun c le _ j μ hm => le_add_of_nonneg_of_le (by positivity) ?_⟩
  have dom : t • c ≤ t • γ := smul_le_smul_of_nonneg_left le t.coe_nonneg
  exact le_trans (show ((t • c) _ j μ : ℝ) ≤ ((t • γ) _ j μ : ℝ) from dom _ j μ)
    (bound _ j μ hm)

variable (many : ∀ j, A.HasFullNorm γ (P.chart (s j) ∘ W))

include many in
private theorem global_limit {t : ℝ≥0} (pos : 0 < t) (le : a ≤ γ)
    (small : P.HasSmallGaps (t • a)) (meets : Ω.MeetsConditions (tests a) (cost a))
    (short : ‖Ω‖ ≤ profileNorm a) :
    Tendsto (mean points (fun i => jet a i) t) atTop (𝓝 Ω) := by
  have hit (j : ℕ) : (tests a) (points j) (t • jet a j) (t * profileNorm a ^ 2) :=
    taylor_test ((many j).of_le le) small
  exact recover pos (fun j => ((many j).of_le le).norm_eq) hit meets short

include many in
/-- The profile pairing is an inner product of the whole limit
bundle filtrations. The two families of weights may differ. -/
theorem global_inner (ac : P.IsChain Interlaced a) (bc : P.IsChain Interlaced b)
    (al : a ≤ γ) (bl : b ≤ γ)
    (ha : Ω.MeetsConditions (tests a) (cost a)) (sa : ‖Ω‖ ≤ profileNorm a)
    (hb : Ψ.MeetsConditions (tests b) (cost b)) (sb : ‖Ψ‖ ≤ profileNorm b) :
    ⟪Ω,Ψ⟫ = profileInner a b := by
  have fa (i : ℕ) := (many i).of_le al
  have fb (i : ℕ) := (many i).of_le bl
  obtain ⟨r,pos,small⟩ := uniform_gaps P (many 0).isCompactlySupported
  have equal (i : ℕ) : dist (jet a i) (jet b i) = dist (jet a 0) (jet b 0) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,dist_sq_eq,dist_sq_eq,
      (fa i).norm_eq,(fb i).norm_eq,(fa 0).norm_eq,(fb 0).norm_eq,
      (many i).inner_digitPoint_of_le al bl,(many 0).inner_digitPoint_of_le al bl]
  have upper := compare_means pos (global_limit many pos al (small a al) ha sa)
    (global_limit many pos bl (small b bl) hb sb) (fun i => (equal i).le)
  have lower := dist_fibre_le Ω Ψ (s 0 : F)
  rw [taylor_fibre fa ac ha sa (fa 0),taylor_fibre fb bc hb sb (fb 0)] at lower
  have h := congrArg (fun z : ℝ => z ^ 2) (upper.antisymm lower)
  rw [dist_sq_eq,dist_sq_eq,taylor_norm fa ac ha sa,taylor_norm fb bc hb sb,
    (fa 0).norm_eq,(fb 0).norm_eq,(many 0).inner_digitPoint_of_le al bl] at h
  linarith

end JetGeometry
