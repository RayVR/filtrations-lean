import DivisorCeiling

/-!
# Sum the divisor estimate over a flag

Each integer level costs at most the same constant. The
top terms of the pairing and the inner product cancel.
-/

noncomputable section
open NumberField IsDedekindDomain RankModule ValuedModule Matrix AdelicModel
  MetricLattice RealFiltration CatZeroCone FiltrationPairing
open scoped House NNReal RealInnerProductSpace

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : AdelicModel F}
  {D S : X.M.Sub Unit}
  (hd : IsDefinableFrom X.steps D)

open Finset

include hd in
theorem divisor_flag :
    ∃ E : ℝ, ∀ (n : ℕ) (z : X.M.Filtration) (R : ℕ),
    z.HasIntegerJumps R → z.StepsIn {U | IsDefinableFrom X.steps U} →
    (X.pairing n).pair z (indicator D) - Real.log n * ⟪z,indicator D⟫ ≤
      X.height z + E * R := by
  obtain ⟨B,price⟩ := divisor_ceiling hd
  refine ⟨2*B-X.boxDeg 0 (⊤ : X.M.Sub Unit),?_⟩
  intro n z R hz steps
  let T := fun j : ℕ => z.step (R - j)
  have pay : ∑ j ∈ range (2 * R), (X.boxDeg 0 (T j) +
      (X.pairing n).pair (indicator (T j)) (indicator D) -
      Real.log n * dim (T j ⊓ D)) ≤ ∑ _j ∈ range (2 * R), B :=
    sum_le_sum fun _ _ => price n _ (steps _)
  have prod : ⟪z,indicator D⟫ = (∑ j ∈ range (2*R),dim (T j ⊓ D)) - R * dim D := by
    rw [inner_eq_lovasz,hz.lovasz_eq_sum (inner_indicator_bot _)]
    simp only [inner_indicator_indicator,top_inf_eq]
    rfl
  rw [prod,AdelicModel.height,hz.lovasz_eq_sum X.boxDeg_bot,
    (X.pairing n).eq_lovasz hz.isFinite,hz.lovasz_eq_sum
      ((X.pairing n).pair_indicator_bot _),FiltrationPairing.pair_indicator_top,mean_indicator]
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat] at pay
  rw [show normalizedLogAbsNorm ((n : 𝓞 F) : F) * val D = Real.log n * dim D by simp]
  unfold T at *
  linarith only [pay]

end JetGeometry
