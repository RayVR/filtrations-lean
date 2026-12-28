import JointTests

/-!
# A unique limit bundle filtration for weighted Taylor data

Use arbitrary polynomial coordinates. Full norm on an infinite
set of integral centres suffices. Every such centre, including
one outside the chosen sequence, has the prescribed fibre.

FullNorm.Curve constructs a curve for linear polynomials.
The proof here uses its estimates for means. The finite tests
come from the parabolic degree inequality of FullNorm.Rules.
-/

noncomputable section
open NumberField Filter Topology ParabolicBundle LimitBundleFiltration
open FiltrationCone CatZeroCone Discrete ModP DigitProfile SpectralMeasure
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}
  {P : PolynomialCoords κ} {a : κ → DigitProfile}
  {W : SampleSpace → κ → 𝓞 F} {s : ℕ ↪ 𝓞 F} {t : ℝ≥0}
  {Ω : LimitBundleFiltration A}

local notation "ζ" u:max => A.digitPoint a (P.chart u ∘ W)
local notation "ρ" => profileNorm a
local notation "Δ" => P.orbitDegreeBound a
local notation "T" => (fun q y b => IsLocalDegreeCondition (A := A) P a W q b y)
local notation "points" => (s.trans (Function.Embedding.mk OnePoint.some OnePoint.coe_injective))
local notation "jets" => (fun j : ℕ => ζ (s j))

/-- Any allowed multiple of the Taylor weight gives the maximal
value for its norm. -/
theorem taylor_test {u : 𝓞 F} (full : A.HasFullNorm a (P.chart u ∘ W))
    (gap : P.HasSmallGaps (t • a)) :
    IsLocalDegreeCondition P a W u (t * ρ^2) (t • ζ u) := by
  rw [← digitPoint_smul,profileNorm_sq,← profileInner_smul_right]
  exact (full.of_le_smul fun _ => le_rfl).isLocalDegreeCondition_digitPoint gap

variable (many : ∀ j, A.HasFullNorm a (P.chart (s j) ∘ W))
  (chain : P.IsChain Interlaced a)

include many chain in
/-- An unused full-norm centre bounds the sum in each finite test. -/
theorem taylor_bound : jointBound T ρ Δ := by
  intro I _ q z b ok inj
  obtain ⟨n,hn⟩ := (eventually_all.2 fun i => block_avoids points (q i)).exists
  have off := notMem_range_markedPointEmbedding inj
    (u := s n) fun i e => hn i 0 (by simpa [block] using e.symm)
  let H := hnFiltration (markedPointEmbedding inj) z
  calc ∑ i, b i - Δ
    _ ≤ ⟪ζ (s n),H.fibre (s n : F)⟫ :=
      (many n).le_inner_fibre_hnFiltration (fun _ => rfl) off chain ok
    _ ≤ ρ * ‖H‖ := by
      rw [← (many n).norm_eq,← H.norm_fibre (s n : F)]
      exact inner_le_norm_mul_norm ..

include many chain in
/-- The degree bound and the norm bound single out one global
filtration. Neither a choice of infinitely many good centres nor
a choice of a positive scalar occurs in its specification. -/
theorem unique_curve :
    ∃! ξ : LimitBundleFiltration A, ξ.MeetsConditions T Δ ∧ ‖ξ‖ ≤ ρ := by
  obtain ⟨r,pos,gaps⟩ := P.exists_hasSmallGaps (many 0).isCompactlySupported
  have tests (j) : T (points j) (r • jets j) (r * ρ^2) := taylor_test (many j) gaps
  have sz : ∀ j, ‖jets j‖ = ρ := fun j => (many j).norm_eq
  have bd := taylor_bound many chain
  exact (unique_iff (s := points) pos sz tests).mpr bd

include many chain in
/-- The fibre is the Taylor digit point at every integral centre
where full norm holds. -/
theorem taylor_fibre (meets : Ω.MeetsConditions T Δ) (short : ‖Ω‖ ≤ ρ)
    {u : 𝓞 F} (full : A.HasFullNorm a (P.chart u ∘ W)) :
    Ω.fibre (u : F) = ζ u := by
  obtain ⟨r,pos,gaps⟩ := P.exists_hasSmallGaps full.isCompactlySupported
  have tests (j) : T (points j) (r • jets j) (r * ρ^2) := taylor_test (many j) gaps
  have limit := recover pos (fun j => (many j).norm_eq) tests meets short
  have fibres : Tendsto (fun n => (mean points jets r n).fibre (u : F)) atTop
      (𝓝 (Ω.fibre (u : F))) := ((continuous_fibre _).tendsto _).comp limit
  have near : ∀ᶠ n in atTop,
      dist (ζ u) ((mean points jets r n).fibre (u : F))^2 ≤ 2*Δ / mass r n := by
    filter_upwards [block_avoids points u] with n off
    let q := block points n
    let y (i : Fin (n+1)) := jets (n+i)
    let h := hnFiltration (markedPointEmbedding q.injective) (fun i => r • y i)
    have bound : mass r n * ρ^2 - Δ ≤ ⟪ζ u,h.fibre (u : F)⟫ := by
      have avoids := notMem_range_markedPointEmbedding q.injective off
      have ok (i : Fin (n+1)) : T (q i) (r • y i) (r * ρ^2) := tests (n+i)
      simpa [mass,mul_assoc] using
        full.le_inner_fibre_hnFiltration (fun _ => rfl) avoids chain ok
    have low : ‖(mean points jets r n).fibre (u : F)‖ ≤ ρ :=
      (norm_fibre ..).trans_le (norm_meanHNFiltration_le pos.ne' _
        fun i => (many (n+i)).norm_eq.le)
    simp only [mean,meanHNFiltration,fibre_smul] at low ⊢
    exact dist_inv_smul_sq_le (by positivity) full.norm_eq.le low bound
  have zero := le_of_tendsto_of_tendsto ((tendsto_const_nhds.dist fibres).pow 2)
    (div_mass_zero r (2*Δ)) near
  simpa [eq_comm] using zero

include many chain in
theorem taylor_norm (meets : Ω.MeetsConditions T Δ) (short : ‖Ω‖ ≤ ρ) :
    ‖Ω‖ = ρ := by
  rw [← Ω.norm_fibre (s 0 : F),taylor_fibre many chain meets short (many 0),(many 0).norm_eq]

end JetGeometry
