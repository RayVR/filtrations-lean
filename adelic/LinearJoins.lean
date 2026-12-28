import JoinExpectation

/-!
# Passage from finite coordinates to any real vector space

Adjoin the constant label to the list. Restriction to this
finite span suffices even when the ambient space has no
chosen basis or topology.
-/

noncomputable section
open MetricLattice ValuedLattice Set Filter Topology MeasureTheory

namespace HeightGeometry.Joins
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {L : Type*} [Lattice L] [MetricLattice L] {u : E → L} {p : E →ₗ[ℝ] ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {r : Ω → E →ₗ[ℝ] ℝ}

theorem ConvexJoins.expect (h : ConvexJoins u p)
    (mr : ∀ x, Measurable (fun ω => r ω x)) (ir : ∀ x, Integrable (fun ω => r ω x) P)
    {e : E} (one : ∀ ω, r ω e = 1)
    (pair : ∀ x, val (u 0 ⊔ u x) = ∫ ω, max 0 (r ω x) ∂P)
    (A : I → E) :
    val (supAll (u ∘ A)) = ∫ ω, supAll (fun i => r ω (A i)) ∂P := by
  classical
  let B (j : Option I) := j.elim e A
  let V := Fintype.linearCombination ℝ B
  let Y (ω : Ω) (j : Option I) := r ω (B j)
  have ev (x : Option I → ℝ) (ω : Ω) : x ⬝ᵥ Y ω = r ω (V x) := by
    simp only [V,Fintype.linearCombination_apply,map_sum,map_smul,dotProduct,Y,smul_eq_mul]
  have hy : Measurable Y := Measurable.of_eval (fun i => mr (B i))
  have iy (x : Option I → ℝ) : Integrable (fun ω => x ⬝ᵥ Y ω) P := by
    simp_rw [ev]
    exact ir _
  have a (ω : Ω) : Pi.single none (1:ℝ) ⬝ᵥ Y ω = 1 := by
    rw [single_dotProduct,one_mul]
    exact one ω
  have two (x : Option I → ℝ) :
      val ((u ∘ V) 0 ⊔ (u ∘ V) x) = ∫ ω, max 0 (x ⬝ᵥ Y ω) ∂P := by
    simp only [Function.comp_apply,map_zero,ev,pair]
  let C (i : I) : Option I → ℝ := Pi.single (some i) 1
  have eq := expected_maximum (h.pull V) hy iy a two C
  have left : (u ∘ V) ∘ C = u ∘ A := by
    funext i
    simp [V,C,Fintype.linearCombination_apply_single,B]
  have right (ω : Ω) (i : I) : C i ⬝ᵥ Y ω = r ω (A i) := by
    rw [show C i = Pi.single (some i) 1 from rfl,single_dotProduct,one_mul]
    rfl
  simp_rw [left,right] at eq
  exact eq

end HeightGeometry.Joins
