import PencilNormLoss

/-!
# A smaller error in the pencil law

Use the same discs and assumptions as for the uniform pencil
estimate. The bound depends on the separate input norms and
the norm of the output. Dropping that information gives a
coefficient of one in place of four.
-/

noncomputable section
open NumberField IsDedekindDomain CatZeroCone FiltrationCone Filter Topology Finset
  ParabolicBundle
open scoped NNReal RealInnerProductSpace House

namespace HeightGeometry.Rate

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {I : Type} [Fintype I] {b : I → OnePoint (𝓞 F)} {s : 𝓞 F}
  {ν : I ↪ OnePoint F} (integral : ∀ i, ν i = (b i).map (algebraMap _ F))
  (off : ↑(s : F) ∉ Set.range ν) {Λ : ℝ≥0}
local notation "outAt(" z ")" => (LimitBundleFiltration.fibre (hnFiltration ν z) (s : F))
local notation "H(" x ")" => (lipschitzHeight Λ x)


include integral off in
theorem pencil_bound {N : ℝ≥0} (one : 1 ≤ N)
    (cap : ∀ i : Option I, ‖(i.elim (.some s) b).elim 0 id‖₊ ≤ N) (x : I → X) :
    H(outAt(x)) ≤ (∑ i, H(x i)) +
      ((Fintype.card I:ℝ)+1)^2 * Real.log (2*N) / 2 *
        ((∑ i, ‖x i‖^2) + (∑ i, ‖x i‖)^2 - pencilCorrection I (∑ i, ‖x i‖) ‖outAt(x)‖) := by
  have inj : Function.Injective (Option.elim · (.some s) b) := by
    refine .of_comp (f := OnePoint.map (algebraMap _ F)) (Option.injective_iff.2 ?_)
    simpa [Function.comp_def,← integral] using And.intro ν.injective off
  obtain ⟨discs⟩ := PoleDiscs.nonempty_of_injective inj one cap
  have nn : 0 ≤ Real.log (2*N) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le one_le_two one)
  have price : Real.log (↑(((2*N)^Fintype.card (Option I)^2)⁻¹ : ℝ≥0) : ℝ) =
      -(((Fintype.card I:ℝ)+1)^2 * Real.log (2*N)) := by
    simp [Real.log_inv,Real.log_pow,Fintype.card_option]
  refine pencil_input integral discs x fun y short => ?_
  simp only [price,neg_neg,← mul_sum,neg_div,neg_mul,sub_neg_eq_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (pencil_norm_loss ν s x y short) (by positivity)

include integral off in
theorem uniform_pencil_bound {N : ℝ≥0} (one : 1 ≤ N)
    (cap : ∀ i : Option I, ‖(i.elim (.some s) b).elim 0 id‖₊ ≤ N)
    {x : I → X} {n r : ℝ} (few : Fintype.card I ≤ n) (total : ∑ i, ‖x i‖ ≤ r) :
    H(outAt(x)) ≤ (∑ i, H(x i)) + (n+1)^2 * Real.log (2*N) * r^2 := by
  have nn : 0 ≤ Real.log (2*N) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le one_le_two one)
  have credit : 0 ≤ pencilCorrection I (∑ i, ‖x i‖) ‖outAt(x)‖ := by
    unfold pencilCorrection
    positivity
  have squares : (∑ i, ‖x i‖^2) + (∑ i, ‖x i‖)^2 -
      pencilCorrection I (∑ i, ‖x i‖) ‖outAt(x)‖ ≤ 2*r^2 := by
    have pos (i : I) (_ : i ∈ univ) := CatZeroCone.norm_nonneg (x i)
    linarith only [credit,sum_sq_le_sq_sum_of_nonneg pos,
      pow_le_pow_left₀ (sum_nonneg pos) total 2]
  apply (pencil_bound (Λ := Λ) integral off one cap x).trans
  apply add_le_add_right
  have price : ((Fintype.card I:ℝ)+1)^2*Real.log (2*N) ≤ (n+1)^2*Real.log (2*N) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (add_le_add_left few 1) 2) nn
  linarith only [mul_le_mul_of_nonneg_left squares
    (show 0 ≤ ((Fintype.card I:ℝ)+1)^2*Real.log (2*N) by positivity),
    mul_le_mul_of_nonneg_right price (sq_nonneg r)]

end HeightGeometry.Rate
