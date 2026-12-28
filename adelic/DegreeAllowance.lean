import BundleRay

/-!
# The exact allowance in the finite tests

A pole of value b attains the lower bound
b - ⟪Ω, const u⟫ on the allowance. Extra maximal tests give
a finite approximation to the optimal allowance. This statement
concerns the allowance for all tests, which can include losses
of local contact as well as the degree of Ω.
-/

noncomputable section
open NumberField Filter Topology ParabolicBundle LimitBundleFiltration
open FiltrationCone CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {T : OnePoint (𝓞 F) → A → ℝ → Prop} {Ω : LimitBundleFiltration A}
  {u : A} {b d ρ : ℝ} {p : OnePoint (𝓞 F)}

/-- The value of any one test is bounded by the allowance plus
the inner product of the global filtration with a constant. -/
theorem single_bound (meets : Ω.MeetsConditions T d) (pole : T p u b) :
    b ≤ d + ⟪Ω,const u⟫ := by
  let q : Unit → OnePoint (𝓞 F) := fun _ => p
  have inj : q.Injective := Function.injective_of_subsingleton _
  have h : b - d ≤ ⟪Ω,hnFiltration (markedPointEmbedding inj) (fun _ => u)⟫ := by
    refine le_trans ?_ (parabolicDegree_le_inner_hnFiltration _ _ meets.finite)
    simpa using meets.sum_sub_le (fun _ : Unit => pole) inj
  rw [hnFiltration_punit] at h
  linarith

/-- The same limit of means must serve every finite allowance.
A tight test then determines the least possible allowance. -/
theorem least_allowance {s : ℕ ↪ OnePoint (𝓞 F)} {x : ℕ → A} {t : ℝ≥0}
    (pos : 0 < t) (size : ∀ i, ‖x i‖ = ρ) (attain : ∀ i, T (s i) (t • x i) (t * ρ^2))
    (meets : Ω.MeetsConditions T d) (short : ‖Ω‖ ≤ ρ)
    (pole : T p u b) (pays : d + ⟪Ω,const u⟫ ≤ b) (e : ℝ) :
    jointBound T ρ e ↔ d ≤ e := by
  constructor
  · intro bound
    obtain ⟨Ψ,ok,le⟩ := exists_of_bound pos size attain bound
    have same := tendsto_nhds_unique (recover pos size attain ok le)
      (recover pos size attain meets short)
    rw [same] at ok
    linarith [single_bound ok pole]
  intro le I _ q z c good inj
  exact (sub_le_sub_left le _).trans (bound_of_meets meets short good inj)

/-- For positive total scalar m the finite test value L recovers
the best allowance from below with error at most ‖u‖²/(2m). -/
theorem finite_allowance {I : Type} [Fintype I]
    {q : Option I → OnePoint (𝓞 F)} {w : I → ℝ≥0} {x : I → A}
    (meets : Ω.MeetsConditions T d) (inj : q.Injective)
    (pole : T (q none) u b) (size : ∀ i, ‖x i‖ = ‖Ω‖)
    (tested : ∀ i, T (q (some i)) (w i • x i) (w i * ‖Ω‖^2))
    (pays : d + ⟪Ω,const u⟫ ≤ b) :
    let m := ∑ i, w i
    let H := hnFiltration (markedPointEmbedding inj) (·.elim u fun i => w i • x i)
    let L := b + m * ‖Ω‖^2 - ‖Ω‖ * ‖H‖
    L ≤ d ∧ 2 * m * (d-L) ≤ ‖u‖^2 := by
  intro m H L
  constructor
  · let z (v : Option I) := v.elim u fun i => w i • x i
    let c (v : Option I) := v.elim b fun i => (w i : ℝ)*‖Ω‖^2
    have ok : ∀ v, T (q v) (z v) (c v) := Option.rec pole tested
    have h : ∑ v, c v - d ≤ ‖Ω‖ * ‖H‖ := bound_of_meets meets le_rfl ok inj
    rw [show ∑ v, c v = b + m * ‖Ω‖^2 by simp [c,m,Finset.sum_mul]] at h
    unfold L
    linarith
  have eq : H = const u ∔ m • Ω := global_ray meets inj pole size tested pays
  have value : ⟪Ω,const u⟫ = b - d := by linarith [single_bound meets pole]
  have norm : ‖H‖^2 = ‖u‖^2 + (m * ‖Ω‖)^2 + 2*m*(b-d) := by
    rw [eq,norm_coneAdd_sq,norm_const,CatZeroCone.norm_smul,inner_comm,
      CatZeroCone.inner_smul_left,value]
    ring
  unfold L
  linarith [sq_nonneg (‖H‖ - m * ‖Ω‖)]

end JetGeometry
