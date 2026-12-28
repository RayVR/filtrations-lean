import PencilTransfer

/-!
# A finite height bound for arbitrary distinct marks

A projective change of coordinate moves the observation to zero.
A dilation clears all the denominators of the finite marks.
The resulting bound can depend on the original marks.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit FiltrationCone Filter Topology
  Finset ParabolicBundle ModP Discrete EntropyCone DigitProfile RealFiltration
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}

open scoped House MatrixGroups OnePoint nonZeroDivisors

variable {I : Type} [Fintype I] (ν : I ↪ OnePoint F) (s : OnePoint F)

private theorem chart_zero [DecidableEq F] :
    ∃ γ : GL (Fin 2) F, γ • s = ↑(0:F) := by
  cases s with
  | infty =>
    use .mkOfDetNeZero !![0, 1; 1, 0] (by simp)
    simp [OnePoint.smul_infty_eq_ite]
  | coe a =>
    use .mkOfDetNeZero !![1, -a; 0, 1] (by simp)
    simp [OnePoint.smul_some_eq_ite]

private theorem integral_chart [DecidableEq F] :
    ∃ γ : GL (Fin 2) F, γ • s = ↑(0:F) ∧
      ∀ i, ∃ p : OnePoint (𝓞 F), γ • ν i = p.map (algebraMap _ F) := by
  obtain ⟨γ,atZero⟩ := chart_zero s
  obtain ⟨d,int⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 F)⁰
    (fun i => (γ • ν i).elim 0 id)
  let a := algebraMap (𝓞 F) F d.val
  have nz : a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (nonZeroDivisors.ne_zero d.property)
  let δ : GL (Fin 2) F := .mkOfDetNeZero !![a, 0; 0, 1] (by simpa)
  have dilate (u : OnePoint F) : δ • u = u.map (a * ·) := by
    cases u <;> simp [δ,OnePoint.smul_some_eq_ite,OnePoint.smul_infty_eq_ite]
  refine ⟨δ*γ,by rw [mul_smul,atZero,dilate]; simp,fun i => ?_⟩
  rw [mul_smul,dilate]
  obtain ⟨c,hc⟩ := int i
  rw [Algebra.smul_def] at hc
  cases h : γ • ν i with
  | infty => exact ⟨∞,rfl⟩
  | coe x =>
    use ↑c
    rw [h] at hc
    exact congrArg (OnePoint.some : F → OnePoint F) hc.symm

theorem finite_fibre_height (off : s ∉ Set.range ν) :
    ∃ c : ℝ, ∀ {x : I → X} {D : I → ℝ}, (∀ i, HeightLE (x i) (D i)) →
      HeightLE ((hnFiltration ν x).fibre s) ((∑ i, D i) + c * ∑ i, ‖x i‖^2) := by
  classical
  obtain ⟨γ,atZero,marks⟩ := integral_chart ν s
  choose b integral using marks
  let μ : I ↪ OnePoint F := γ • ν
  have coe : ((0 : 𝓞 F) : F) = 0 := map_zero (algebraMap (𝓞 F) F)
  have away : ↑((0 : 𝓞 F) : F) ∉ Set.range μ := by
    rintro ⟨i,eq⟩
    apply off
    refine ⟨i,?_⟩
    have same : γ • ν i = γ • s := by simpa only [atZero,coe,μ,smul_apply] using eq
    exact (MulAction.toPerm γ).injective same
  let size (i : Option I) := ‖(i.elim (.some (0:𝓞 F)) b).elim 0 id‖₊
  obtain ⟨B,hB⟩ := Finite.exists_le size
  let N := max 1 B
  have cap (i : Option I) : size i ≤ N := le_max_of_le_right (hB i)
  refine ⟨((Fintype.card I:ℝ)+1)^3 * Real.log (2*N)/2,fun {x D} hx => ?_⟩
  have ht := Rate.near_fibre (ν := μ) integral away (le_max_left 1 B) cap
    (r := fun _ => 0) hx
  have eq : (hnFiltration ν x).fibre s = (hnFiltration μ x).fibre ↑((0 : 𝓞 F) : F) := by
    simpa only [Equiv.refl_apply,atZero,coe] using
      (fibre_hnFiltration_mobius_equiv μ x s γ (ν' := ν) (Equiv.refl I) (fun _ => rfl))
  rw [eq]
  simpa only [sum_const_zero] using ht

end HeightGeometry
