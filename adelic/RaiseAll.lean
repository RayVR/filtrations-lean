import MatrixGain
import BasisTranslation

/-!
# Raise every column from a common lower bound

At a constant input the image is a power. Raise the
columns one at a time. The change formula for the
volume and the exchange formula for bases agree
at every step.
-/

noncomputable section
open Set Matrix ValuedModule MetricLattice ValuedLattice
namespace HeightGeometry.Columns
variable {K R I : Type} [Field K] [Fintype R] {M : ValuedModule K}
  {v : I → Matrix R Unit K} {U : I → M.Sub Unit} {B : M.Sub R}
  {A C : M.Sub Unit} {i : I}
open MeasureTheory HeightGeometry.Joins HeightGeometry.Bases
variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {Ω J : Type} [Nonempty Ω] [MeasurableSpace Ω] {r : Ω → E →ₗ[ℝ] ℝ}
  {P : Measure Ω} {u : E → M.Sub Unit} {X : J → Ω → ℝ}
  (ir : ∀ x, Integrable (fun ω => r ω x) P)
  (values : Values u r P) (closed : ∀ f, Selection X f → Polyhedral r f)
variable [Fintype I] {F : I → Ω → ℝ} {g : Ω → ℝ}

include ir values closed

theorem raise_all (span : Submodule.span K (range v) = ⊤)
    (low : ∀ i a, g a ≤ F i a) (base : Represents u r g A)
    (sg : Selection X g) (pow : val (A.pow R) = Fintype.card R * val A)
    (sel : ∀ i, Selection X (F i)) (rep : ∀ i, Represents u r (F i) (U i))
    (gen : Generates v U B) :
    Integrable (optimum K v F) P ∧ val B = ∫ a, optimum K v F a ∂P := by
  classical
  let weights (s : Finset I) (j : I) := if j ∈ s then F j else g
  let spaces (s : Finset I) (j : I) := if j ∈ s then U j else A
  have choose (s : Finset I) (j : I) : Selection X (weights s j) := by
    unfold weights
    split
    · exact sel _
    exact sg
  have tags (s : Finset I) (j : I) : Represents u r (weights s j) (spaces s j) := by
    unfold spaces weights
    split
    · exact rep _
    exact base
  suffices all : ∀ s, ∃ D, Generates v (spaces s) D ∧
      Integrable (optimum K v (weights s)) P ∧ val D = ∫ a, optimum K v (weights s) a ∂P by
    obtain ⟨D,h,k⟩ := all Finset.univ
    have e : spaces Finset.univ = U := by ext1 j; simp [spaces]
    have f : weights Finset.univ = F := by ext1 j; simp [weights]
    rw [e] at h
    rwa [h.unique gen,f] at k
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have e : spaces ∅ = fun _ => A := by ext1 j; simp [spaces]
    have f : optimum K v (weights ∅) = fun a => (Fintype.card R:ℝ) * g a := by
      funext a
      simp only [optimum,weights,Finset.notMem_empty,ite_false]
      exact best_constant span _
    rw [e,f]
    refine ⟨_,power span A,(base.polyhedral.integrable ir).const_mul _,?_⟩
    rw [pow,base.value values,integral_const_mul]
  | @insert i s hi ih =>
    obtain ⟨D,gd,int,eq⟩ := ih
    have off (j : I) (ne : j ≠ i) : spaces (insert i s) j = spaces s j := by
      simp [spaces,ne]
    have off' (j : I) (ne : j ≠ i) : weights (insert i s) j = weights s j := by
      simp [weights,ne]
    have le (a : Ω) : weights s i a ≤ weights (insert i s) i a := by
      simpa [weights,hi] using low i a
    have inc := (tags s i).le values (tags (insert i s) i) le
    exact ⟨_,gd.raise off inc,matrix_gain ir values closed gd (choose s) (tags s)
      (choose (insert i s) i) (tags (insert i s) i) off' le int eq⟩

end HeightGeometry.Columns
