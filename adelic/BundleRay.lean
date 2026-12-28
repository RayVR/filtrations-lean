import JointTests

/-!
# A global formula for a Harder–Narasimhan filtration

Let Ω meet the finite tests with degree allowance d. Add weights
wᵢ xᵢ of maximal test value, with total scalar m. A weight u
at the remaining point absorbs the degree if its test value is
at least d plus the inner product of Ω with the constant u.
Then the entire filtration equals const u ∔ m Ω. If the pole
falls short by ε, the squared error is at most 2 m ε.
-/

noncomputable section
open NumberField Filter ParabolicBundle LimitBundleFiltration FiltrationCone CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F I : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  [Fintype I] {q : Option I → OnePoint (𝓞 F)} {T : OnePoint (𝓞 F) → A → ℝ → Prop}
  {Ω : LimitBundleFiltration A} {x : I → A} {u : A} {w : I → ℝ≥0} {d b : ℝ}

/-- With only the pole nonzero, the initial filtration is constant. -/
private theorem pole_only (ν : Option I ↪ OnePoint F) (u : A) :
    hnFiltration ν (·.elim u fun _ => 0) = const u := by
  refine hnFiltration_eq_const ν ?_ ?_
  · simpa using norm_hnFiltration_le ν (·.elim u fun _ => 0)
  simp [inner_self]

/-- All marked points together move the filtration by at most
the sum of the norms of the weights. -/
private theorem travel (ν : Option I ↪ OnePoint F) (u : A) (w : I → ℝ≥0)
    (size : ∀ i, ‖x i‖ = ‖Ω‖) :
    dist (hnFiltration ν (·.elim u fun i => w i • x i)) (const u) ≤
      (∑ i, w i : ℝ≥0) * ‖Ω‖ := by
  have near := dist_hnFiltration_le ν (·.elim u fun i => w i • x i) (·.elim u fun _ => 0)
  rw [pole_only] at near
  simpa [← CatZeroCone.norm_def,CatZeroCone.norm_smul,size,Finset.sum_mul] using near

/-- The squared error depends on the total mass and the shortfall
at the pole. It does not depend on the number of marked points. -/
theorem ray_error (meets : Ω.MeetsConditions T d) (inj : q.Injective)
    (pole : T (q none) u b) (size : ∀ i, ‖x i‖ = ‖Ω‖)
    (tested : ∀ i, T (q (some i)) (w i • x i) (w i * ‖Ω‖^2))
    {ε : ℝ} (pays : d + ⟪Ω,const u⟫ ≤ b + ε) :
    let m := ∑ i, w i
    let H := hnFiltration (markedPointEmbedding inj) (·.elim u fun i => w i • x i)
    dist H (const u ∔ m • Ω)^2 ≤ 2*m*ε := by
  intro m H
  let z (v : Option I) := v.elim u fun i => w i • x i
  let c (v : Option I) := v.elim b fun i => (w i : ℝ)*‖Ω‖^2
  have ok : ∀ v, T (q v) (z v) (c v) := Option.rec pole tested
  have test : ∑ v, c v - d ≤ ⟪Ω,H⟫ :=
    (meets.sum_sub_le ok inj).trans (parabolicDegree_le_inner_hnFiltration _ _ meets.finite)
  have value : ∑ v, c v = b + m * ‖Ω‖^2 := by simp [c,m,Finset.sum_mul]
  rw [value] at test
  have gain : ⟪Ω,const u⟫ + m * ‖Ω‖^2 - ε ≤ ⟪Ω,H⟫ := by linarith
  have speed : dist H (const u) ≤ m * ‖Ω‖ := travel _ u w size
  refine (dist_coneAdd_sq_le ..).trans ?_
  rw [CatZeroCone.norm_smul,CatZeroCone.inner_smul_left,CatZeroCone.inner_smul_left]
  have h := pow_le_pow_left₀ dist_nonneg speed 2
  linarith [mul_le_mul_of_nonneg_left gain m.coe_nonneg]

/-- If the pole pays the full degree, the filtration depends only
on the total mass. This equality holds before evaluation at a fibre. -/
theorem global_ray (meets : Ω.MeetsConditions T d) (inj : q.Injective)
    (pole : T (q none) u b) (size : ∀ i, ‖x i‖ = ‖Ω‖)
    (tested : ∀ i, T (q (some i)) (w i • x i) (w i * ‖Ω‖^2))
    (pays : d + ⟪Ω,const u⟫ ≤ b) :
    hnFiltration (markedPointEmbedding inj) (·.elim u fun i => w i • x i) =
      const u ∔ (∑ i, w i) • Ω := by
  simpa using ray_error meets inj pole size tested (ε := 0) (by simpa using pays)

/-- The same formula holds at a specified fibre when its inner
product with u also lies within the pole allowance. The point
may be among the marked points of the filtration. -/
theorem ray_and_fibre (meets : Ω.MeetsConditions T d) (inj : q.Injective)
    (pole : T (q none) u b) (size : ∀ i, ‖x i‖ = ‖Ω‖)
    (tested : ∀ i, T (q (some i)) (w i • x i) (w i * ‖Ω‖^2))
    {v : OnePoint F} (pays : d + ⟪Ω.fibre v,u⟫ ≤ b) :
    let m := ∑ i, w i
    let H := hnFiltration (markedPointEmbedding inj) (·.elim u fun i => w i • x i)
    H = const u ∔ m • Ω ∧ H.fibre v = u ∔ m • Ω.fibre v := by
  intro m H
  have le : ⟪Ω,const u⟫ ≤ ⟪Ω.fibre v,u⟫ := inner_const_le_inner_fibre ..
  refine ⟨global_ray meets inj pole size tested (by linarith),?_⟩
  apply eq_coneAdd_smul_of_dist_le
  · have near := (dist_fibre_le H (const u) v).trans (travel _ u w size)
    rwa [fibre_const,← Ω.norm_fibre v] at near
  let z (i : Option I) := i.elim u fun j => w j • x j
  let c (i : Option I) := i.elim b fun j => (w j : ℝ)*‖Ω‖^2
  have ok : ∀ i, T (q i) (z i) (c i) := Option.rec pole tested
  have lower : ∑ i, c i - d ≤ ⟪Ω,H⟫ :=
    (meets.sum_sub_le ok inj).trans (parabolicDegree_le_inner_hnFiltration _ _ meets.finite)
  have value : ∑ i, c i = b + m * ‖Ω‖^2 := by simp [c,m,Finset.sum_mul]
  have fibres : ⟪Ω,H⟫ ≤ ⟪Ω.fibre v,H.fibre v⟫ := by
    rw [fibre_eq_limitFibre,fibre_eq_limitFibre]
    exact inner_le_inner_limitFibre ..
  rw [Ω.norm_fibre]
  rw [value] at lower
  linarith

end JetGeometry
