import Height

/-!
# Heights of fibres over arbitrary rational configurations

Move the observation to zero. Then clear the denominators of
all the other finite points with a single dilation. This lets
the integral pencil bound apply away from the marks.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Filter Topology
open scoped NNReal RealInnerProductSpace Matrix nonZeroDivisors

namespace JetGeometry
variable {F I : Type} [Field F] [NumberField F] [Fintype I] {A : FiltrationCone F}

open OnePoint
open scoped House

private theorem integral_configuration [DecidableEq F] (ν : I ↪ OnePoint F) (s : OnePoint F) :
    ∃ (γ : GL (Fin 2) F) (b : I → OnePoint (𝓞 F)),
      γ • s = ((0 : F) : OnePoint F) ∧
      ∀ i, γ • ν i = OnePoint.map (algebraMap (𝓞 F) F) (b i) := by
  classical
  obtain ⟨g,hg⟩ : ∃ g : GL (Fin 2) F, g • s = ((0 : F) : OnePoint F) := by
    cases s with
    | infty =>
      refine ⟨.mkOfDetNeZero !![0,1;1,0] (by simp [Matrix.det_fin_two]),?_⟩
      simp [OnePoint.smul_infty_eq_ite]
    | coe s =>
      refine ⟨.mkOfDetNeZero !![1,-s;0,1] (by simp [Matrix.det_fin_two]),?_⟩
      simp [OnePoint.smul_some_eq_ite]
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 F)⁰
    (fun i => (g • ν i).elim 0 id)
  have ne : (d.val : F) ≠ 0 := fun e =>
    nonZeroDivisors.ne_zero d.property (RingOfIntegers.coe_injective (e.trans (map_zero (algebraMap (𝓞 F) F)).symm))
  let l : GL (Fin 2) F := .mkOfDetNeZero !![(d.val : F),0;0,1] (by simp [Matrix.det_fin_two,ne])
  have rep (i : I) : ∃ a : OnePoint (𝓞 F),
      l • (g • ν i) = OnePoint.map (algebraMap (𝓞 F) F) a := by
    obtain ⟨x,hx⟩ := h i
    cases e : g • ν i with
    | infty => exact ⟨∞,by simp [l,OnePoint.smul_infty_eq_ite]⟩
    | coe y =>
      refine ⟨↑x,?_⟩
      rw [e] at hx
      simpa [l,OnePoint.smul_some_eq_ite,Algebra.smul_def] using
        congrArg (fun u : F => (u : OnePoint F)) hx.symm
  choose b ok using rep
  exact ⟨l*g,b,by rw [mul_smul,hg]; simp [l,OnePoint.smul_some_eq_ite],
    fun i => by rw [mul_smul,ok]⟩

theorem finite_height_fibre {ν : I ↪ OnePoint F} {z : I → A} {s : OnePoint F}
    (off : s ∉ Set.range ν) (finite : ∀ i, ∃ c, HeightLE (z i) c) :
    ∃ d, HeightLE ((hnFiltration ν z).fibre s) d := by
  classical
  obtain ⟨γ,b,zero,integral⟩ := integral_configuration ν s
  let μ : I ↪ OnePoint F := ⟨fun i => γ • ν i,(MulAction.injective γ).comp ν.injective⟩
  have h : (↑((0 : 𝓞 F) : F) : OnePoint F) ∉ Set.range μ := by
    rintro ⟨i,hi⟩
    apply off
    refine ⟨i,MulAction.injective γ ?_⟩
    change γ • ν i = γ • s
    rw [zero]
    simpa only [map_zero] using! hi
  have hμ (i) : μ i = OnePoint.map (algebraMap (𝓞 F) F) (b i) := integral i
  let norm (v : Option I) := ‖(v.elim (↑(0 : 𝓞 F) : OnePoint (𝓞 F)) b).elim 0 id‖₊
  let N := max 1 (Finset.univ.sup norm)
  have le (v) : norm v ≤ N := le_max_of_le_right (Finset.le_sup (Finset.mem_univ v))
  choose c bound using finite
  rw [fibre_hnFiltration_mobius μ z s γ (ν' := ν) (fun _ => rfl),zero,
    ← map_zero (algebraMap (𝓞 F) F)]
  let r := ∑ i, ‖z i‖
  refine ⟨∑ i, c i + 4 * ((Fintype.card I:ℝ)+1)^2 * Real.log (2*N) * r^2,fun Λ => ?_⟩
  rw [mul_zero,add_zero]
  have up (i) : lipschitzHeight Λ (z i) ≤ c i := by simpa using bound i Λ
  exact (lipschitzHeight_fibre_hnFiltration_le (Λ := Λ) hμ h
    (le_max_left 1 (Finset.univ.sup norm)) le (z := z) le_rfl le_rfl).trans
    (add_le_add_left (Finset.sum_le_sum fun i _ => up i) _)

end JetGeometry
