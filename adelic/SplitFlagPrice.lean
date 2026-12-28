import SplitBoxGap
import SplitAction
import Height

/-!
# A uniform lower bound on heights

Every definable flag satisfies the bound. In the limit
this prevents approximation of the moving complement by
flags of smaller normalized height.
-/

noncomputable section
open NumberField ValuedModule RankModule MetricLattice RealFiltration CatZeroCone
  CatZeroCone.Ultralimit FiltrationCone Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {A C D : X.M.Sub Unit}
variable (ha : IsDefinableFrom X.steps A) (hc : IsDefinableFrom X.steps C)
  (hd : IsDefinableFrom X.steps D) (h : IsCompl A D) (g : IsCompl A C)

open Finset

include ha hc hd h g in
theorem split_flag_price :
    ∃ E : ℝ, ∀ (n : ℕ) (hn : 0 < n) (z : X.M.Filtration) (R : ℕ),
      z.HasIntegerJumps R → z.StepsIn {U | IsDefinableFrom X.steps U} →
      let Y := (splitScale h (n : F) (Nat.cast_ne_zero.mpr hn.ne')).app C
      Real.log n *
        (2 * ⟪indicator Y,z⟫ - ⟪indicator (C ⊓ D),z⟫ - ⟪indicator (C ⊔ D),z⟫) ≤
        X.height z + E * R := by
  obtain ⟨B,price⟩ := split_price ha hc hd h g
  refine ⟨2*B-X.boxDeg 0 (⊤ : X.M.Sub Unit),?_⟩
  intro n hn z R hz steps Y
  let T := (fun j : ℕ => z.step (R - j))
  have pay : ∑ j ∈ range (2 * R), (X.boxDeg 0 (T j) + Real.log n *
      (2 * dim (Y ⊓ T j) - dim ((C ⊓ D) ⊓ T j) - dim ((C ⊔ D) ⊓ T j))) ≤
      ∑ _j ∈ range (2 * R), B :=
    sum_le_sum fun _ _ => price n hn _ (steps _)
  have pair (U : X.M.Sub Unit) :
      ⟪indicator U,z⟫ = (∑ j ∈ range (2 * R), dim (U ⊓ T j)) - R * dim U := by
    rw [inner_indicator_eq_lovasz_val_inf,hz.lovasz_eq_sum (by rw [inf_bot_eq]; exact dim_bot),inf_top_eq]
  have top : 2 * dim Y - dim (C ⊓ D) - dim (C ⊔ D) = 0 := by
    rw [show dim Y = dim C from Reduction.dim_app _ _]
    linarith only [interval_dimensions h g]
  rw [AdelicModel.height,hz.lovasz_eq_sum X.boxDeg_bot,pair,pair,pair]
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat] at pay
  linarith only [pay,congrArg (Real.log n * R * ·) top]

end JetGeometry
