import DegreeAllowance

/-!
# Two tight tests determine the geometric degree

For one point, the excess over the product with a constant
is bounded by the degree. Apply this bound separately at
two distinct points. The joint test subtracts the allowance
only once, so two tight tests force equality of the degree
and the allowance.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration FiltrationCone CatZeroCone
open scoped RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {T : OnePoint (𝓞 F) → A → ℝ → Prop} {Ω : LimitBundleFiltration A}
  {u v : A} {b c d : ℝ} {p q : OnePoint (𝓞 F)}

/-- The degree is at least the allowance less the sum of the
two shortfalls. -/
theorem two_tests (h : Ω.MeetsConditions T d) (ne : p ≠ q)
    (left : T p u b) (right : T q v c) :
    b+c-d ≤ ⟪Ω,const u⟫ + ⟪Ω,const v⟫ + Ω.degree := by
  let r : Option Unit → OnePoint (𝓞 F) := (·.elim p fun _ => q)
  let z : Option Unit → A := (·.elim u fun _ => v)
  let y : Option Unit → ℝ := (·.elim b fun _ => c)
  have inj : r.Injective := by
    rintro (_|i) (_|j) e <;> simp_all [r,Ne.symm ne]
  have hit : ∀ i, T (r i) (z i) (y i) := Option.rec left fun _ => right
  let ν := markedPointEmbedding inj
  calc
    b + c - d = ∑ i, y i - d := by simp [y]
    _ ≤ parabolicDegree ν z Ω := h.sum_sub_le hit inj
    _ ≤ ∑ i, (⟪Ω,const (z i)⟫ + Ω.degree) - Ω.degree :=
      sub_le_sub (Finset.sum_le_sum fun i _ => h.finite.localParabolicDegree_le (ν i) (z i)) le_rfl
    _ = _ := by simp [z]; ring

/-- When both shortfalls vanish, the numerical allowance equals
the geometric degree. -/
theorem degree_of_two_poles (h : Ω.MeetsConditions T d) (ne : p ≠ q)
    (left : T p u b) (right : T q v c)
    (tight : d + ⟪Ω,const u⟫ ≤ b) (tight' : d + ⟪Ω,const v⟫ ≤ c) :
    Ω.degree = d := by
  exact h.degree_le.antisymm (by linarith [two_tests h ne left right])

end JetGeometry
