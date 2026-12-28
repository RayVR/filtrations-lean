import ShortResponse

/-!
# A pencil estimate for arbitrary weights

Short representatives allow the original norms in the error term.
The proof keeps each radius separate until the last estimate.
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


include integral in
theorem pencil_input {r : Option I → ℝ≥0}
    (discs : PoleDiscs (Option.elim · (.some s) b) r)
    (x : I → X) {c : ℝ}
    (bound : ∀ y : I → X, (∀ i, ‖y i‖^2 + dist (y i) (x i)^2 ≤ ‖x i‖^2) →
      (∑ i : I, -(Real.log (r i))/2 * ‖y i‖^2) - Real.log (r none)/2 * ‖outAt(y)‖^2 ≤ c) :
    H(outAt(x)) ≤ (∑ i, H(x i)) + c := by
  apply short_family x Λ
  intro y e mem short
  have ht := lipschitzHeight_fibre_hnFiltration_le_of_forall_le
    (Λ := Λ) integral discs (z := y) (c := e) (fun i M => by simpa using mem i M)
  have lip := lipschitzHeight_le_add_dist (Λ := Λ) (T := (0 : X → ℝ))
    (x := outAt(x)) (y := outAt(y))
  have d := dist_fibre_hnFiltration_le ν y x (s : F)
  rw [dist_comm outAt(x)] at lip
  have price := bound y short
  simp only [sum_sub_distrib,neg_div,neg_mul,sum_neg_distrib] at ht price
  rw [sum_add_distrib,← Finset.mul_sum]
  linarith only [lip,ht,price,mul_le_mul_of_nonneg_left d Λ.coe_nonneg]

include integral in
theorem pencil_radii {r : Option I → ℝ≥0}
    (discs : PoleDiscs (Option.elim · (.some s) b) r) (x : I → X) :
    H(outAt(x)) ≤ (∑ i, H(x i)) +
      ((∑ i : I, max 0 (-Real.log (r i)/2) * ‖x i‖^2) +
        max 0 (-Real.log (r none)/2) * (∑ i, ‖x i‖)^2) := by
  refine pencil_input integral discs x fun y h => ?_
  have sq (i : I) : ‖y i‖^2 ≤ ‖x i‖^2 :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans (h i)
  have le (i : I) : ‖y i‖ ≤ ‖x i‖ := le_of_sq_le_sq (sq i) (CatZeroCone.norm_nonneg _)
  have upper : ‖outAt(y)‖ ≤ ∑ i, ‖x i‖ :=
    (norm_fibre_hnFiltration_le ..).trans (sum_le_sum fun i _ => le i)
  rw [sub_eq_add_neg,← neg_mul,← neg_div]
  refine add_le_add (sum_le_sum fun i _ => ?_) ?_
  · exact mul_le_mul (le_max_right ..) (sq i) (sq_nonneg _) (le_max_left ..)
  exact mul_le_mul (le_max_right ..)
    (pow_le_pow_left₀ (CatZeroCone.norm_nonneg _) upper 2) (sq_nonneg _) (le_max_left ..)

end HeightGeometry.Rate
