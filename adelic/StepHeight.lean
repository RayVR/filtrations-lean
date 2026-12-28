import StepPrice
import StepBound

/-!
# A bound on products gives a single invariant height

The price of k steps is now kc. The bound on congruence
defects remains valid if any further steps are put beside the
chosen subspace and their price is added to the bound.
-/

noncomputable section
open NumberField ValuedModule RankModule Matrix Discrete Gaussian
open GaussianModel.Definable GlobalLattices
namespace HeightGeometry.Prices
variable {K : Type} [Field K] [NumberField K]
 {G : GaussianModel K} (L : GlobalLattices G) (c : ℝ)

variable (F : LocalLogVolumeFamily K)
local notation "D" => GaussianModel.Definable (GaussianLogVolume.model
  (LocalLogVolumeFamily.toGaussianLogVolume F))
local notation "L₀" => (LocalLogVolumeFamily.localLattices F)
local notation "HC(" A "," b ")" =>
  (LocalLogVolumeFamily.IsHadamardConst F L₀ A b)

attribute [local simp] Sub.ext_iff Sum.forall_fun_iff_forall_elim Sum.exists_fun_iff_exists_elim
  Sub.mem_map_selectionMatrix Sum.elim_eq_iff Sum.comp_elim Sum.elim_comp_map

theorem price_from_products (le : c ≤ Real.log 2)
    (cost : ∀ {I : Type} [Fintype I] (U : I → F.model.steps), HC((box U),(Fintype.card I*c))) :
    ∃ η, Allowed L₀ η ∧ ∀ {I : Type} [Fintype I] (U : I → F.model.steps),
      η (box U) ≤ Fintype.card I * c := by
  apply invariant_price (c := c)
  let good (A : D) (x : ℝ) := ∀ ⦃I : Type⦄ [Fintype I] (V : I → F.model.steps),
    HC((A.directSum (box V)),(x + Fintype.card I*c))
  have add {A : D} {I : Type} [Fintype I] (U : I → F.model.steps) {x b : ℝ}
      (old : good A x) (hc : c ≤ b) : good (A.directSum (box U)) (Fintype.card I*b+x) := by
    intro J _ V
    have k : HC(((A.directSum (box U)).directSum (box V)),
        (x + Fintype.card (I ⊕ J)*c)) :=
      (old (Sum.elim U V)).map (Equiv.sumAssoc ..)
        (by simp [Equiv.sumAssoc,← Function.comp_assoc,and_assoc])
    intro R _ p n d hd
    filter_upwards [k p n d hd] with T h
    refine h.trans (add_le_add_left ?_ _)
    rw [Fintype.card_sum,Nat.cast_add,add_mul]
    linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]
  have old {A B : D} {t x} (u : GlobalLattices.Builds L₀ A B t) (ok : good A x) :
      good B (t+x) := by
    induction u generalizing x with
    | trans _ _ f g => simpa only [add_assoc] using g (f ok)
    | box U => exact add U ok le
    | map f e =>
      intro I _ V
      rw [zero_add]
      exact (ok V).map _ (directSum_eq_map e (box V))
    | infKer p s n =>
      intro I _ V
      rw [← infKer_fromCols_zero,← price_fromCols_zero p s n (box V),add_assoc]
      exact (ok V).infKer ..
  have run {A B : D} {t x} (u : StepPrice L₀ c A B t) (ok : good A x) :
      good B (t+x) := by
    induction u generalizing x with
    | trans _ _ f g => simpa only [add_assoc] using g (f ok)
    | usual b => exact old b ok
    | steps U => exact add U ok le_rfl
  intro x h
  have start : good zero 0 := by
    intro I _ V
    rw [zero_add]
    exact (cost V).map _ (zero_directSum_eq_map _)
  simpa using (run h start (nofun : Empty → _)).nonneg

end HeightGeometry.Prices
