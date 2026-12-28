import JointTests

/-!
# Finite tests with a common bound on the whole family

Let H be the Harder–Narasimhan filtration for one finite family.
The estimates use ‖H‖² + 2 deg H, which can be strictly smaller
than the square of the sum of the norms of the weights.
No individual test has to attain its largest possible value.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration FiltrationCone CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F I J : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  [Fintype I] [Fintype J] {T : OnePoint (𝓞 F) → A → ℝ → Prop}
  {q : I → OnePoint (𝓞 F)} {z : I → A} {b : I → ℝ}
  {r : J → OnePoint (𝓞 F)} {y : J → A} {c : J → ℝ}
  {ρ d ε e : ℝ} {m : ℝ≥0} {Ω : LimitBundleFiltration A}

local notation "H[" u ", " v "]" => hnFiltration (markedPointEmbedding u) v

/-- A finite family determines all disjoint tests up to a loss.
The loss depends on the other weights only through the square of
the sum of their norms. -/
theorem transfer_tests (bound : jointBound T ρ d)
    (i : q.Injective) (ok : ∀ a, T (q a) (z a) (b a)) (pos : 0 < m)
    (energy : ‖H[i,z]‖^2 + 2*(H[i,z]).degree + (m*ρ)^2 ≤
      2*m*((∑ a, b a)+ε))
    (j : r.Injective) (good : ∀ a, T (r a) (y a) (c a))
    (apart : ∀ a u, q a ≠ r u) :
    ∑ a, c a - d - ε - (∑ a, ‖y a‖)^2 / (2*m) ≤
      parabolicDegree (markedPointEmbedding j) y (m⁻¹ • H[i,z]) := by
  let v := Sum.elim q r
  let w := Sum.elim z y
  let f := Sum.elim b c
  have inject : v.Injective := i.sumElim j apart
  have all : ∀ a, T (v a) (w a) (f a) := Sum.forall.2 ⟨ok,good⟩
  let h := H[inject,w]
  let g := H[i,z]
  let γ := ∑ a, localParabolicDegree (markedPointEmbedding j a) (y a) g
  let S := ∑ a, ‖y a‖
  have upper : (∑ a, b a) + (∑ a, c a) - d ≤ ρ*‖h‖ := by
    simpa only [Fintype.sum_sum_type,f,Sum.elim_inl,Sum.elim_inr] using bound all inject
  have add : ‖h‖^2 ≤ ‖g‖^2 + 2*γ + S^2 :=
    norm_hnFiltration_sumElim_sq_le (markedPointEmbedding inject) z y
  have pm : 0 < (m : ℝ) := pos
  have together : 2*m*((∑ a, c a)-d-ε) ≤ 2*(γ-g.degree)+S^2 := by
    change ‖g‖^2 + 2*g.degree + (m*ρ)^2 ≤ _ at energy
    linarith [mul_le_mul_of_nonneg_left upper pm.le, sq_nonneg (‖h‖-m*ρ)]
  have finite := (isGradientOn_hnFiltration (markedPointEmbedding i) z).mem
  calc (∑ a, c a) - d - ε - S^2/(2*m)
    _ ≤ (m⁻¹ : ℝ≥0)*(γ-g.degree) := by
      rw [NNReal.coe_inv]
      field_simp
      linarith
    _ ≤ parabolicDegree (markedPointEmbedding j) y (m⁻¹ • g) := by
      grw [parabolicDegree, (finite.degreeLE.smul m⁻¹).degree_le]
      simp [localParabolicDegree_smul_right, ← Finset.mul_sum, mul_sub, γ,g]

/-- A lower bound on the parabolic degree for one family controls
the distance to its normalized filtration. The comparison point
need not be in the ball of radius ρ. -/
theorem distance_to_family (i : q.Injective) (pos : 0 < m)
    (energy : ‖H[i,z]‖^2 + 2*(H[i,z]).degree + (m*ρ)^2 ≤
      2*m*((∑ a, b a)+ε))
    (finite : Ω.HasFiniteDegree)
    (large : ∑ a, b a - e ≤ parabolicDegree (markedPointEmbedding i) z Ω) :
    dist Ω (m⁻¹ • H[i,z])^2 ≤ ‖Ω‖^2-ρ^2 + 2*(ε+e)/m := by
  have inner := large.trans (parabolicDegree_le_inner_hnFiltration _ _ finite)
  rw [dist_sq_eq, CatZeroCone.norm_smul, CatZeroCone.inner_smul_right, NNReal.coe_inv]
  have pm : 0 < (m : ℝ) := pos
  field_simp
  linarith [(H[i,z]).degree_nonneg, mul_le_mul_of_nonneg_left inner pm.le]

/-- The finite numerical inequality controls the norm after division
by the scale, even when some weights are very large. -/
theorem family_norm_error (bound : jointBound T ρ d)
    (i : q.Injective) (ok : ∀ a, T (q a) (z a) (b a)) (pos : 0 < m)
    (energy : ‖H[i,z]‖^2 + 2*(H[i,z]).degree + (m*ρ)^2 ≤
      2*m*((∑ a, b a)+ε)) :
    (‖m⁻¹ • H[i,z]‖-ρ)^2 ≤ 2*(ε+d)/m := by
  rw [CatZeroCone.norm_smul,NNReal.coe_inv]
  have pm : 0 < (m : ℝ) := pos
  field_simp
  linarith [(H[i,z]).degree_nonneg, mul_le_mul_of_nonneg_left (bound ok i) pm.le]

end JetGeometry
