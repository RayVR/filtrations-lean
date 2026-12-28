import ModelRange
import BinarySweep

/-!
# Mixing the counts of linear conditions

A congruence on the intersection of two boxes is the difference
between the counts for two bordered systems. Only surjective
matrices are needed for the integral.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix Filter Topology
  Discrete Discrete.PartitionProfile Gaussian MeasureTheory ProbabilityTheory
open scoped NNReal House

namespace HeightGeometry.Scales
variable {O : Type} [CommRing O] {I J : Type} [Fintype I] [Fintype J]
  (J₀ : ConvexLogVolume O) (p : Matrix I J O) (s : J → Label)
  {ρ : ProbabilityMeasure ℝ≥0}
  (small : ∀ᵐ v ∂(ρ : Measure ℝ≥0), v ≤ 1)
  {L : (ℝ≥0 → ℝ) →ₗ[ℝ] ℝ}
  (avg : ∀ f : ℝ≥0 → ℝ, Integrable f ρ → L f = ∫ v, f v ∂ρ)
local notation "V" => ((Site →₀ ℝ) × ℝ)


open Gaussian.ConvexLogVolume PlaceModule MetricLattice ValuedLattice
variable (n : ℕ)
local notation "M₀" => (averageConvex J₀ small avg)
local notation "at₀(" H "," t ")" =>
  (PlaceModule.ball (ConvexLogVolume.placeModule H) t)
local notation "conv(" H "," s "," c ")" =>
  (at₀(H,0) J ⊓ Sub.box (ConvexLogVolume.lattice H ∘ (c • s)))
local notation "levels(" H "," s ")" =>
  (Sub.box (fun j => ConvexLogVolume.step H (s j)))
local notation "dim₀(" H "," p "," s "," c ")" =>
  (Sub.conditions conv(H,s,c) p (at₀(H,(n:ℤ)) I))
local notation "dim₁(" H "," p "," s ")" =>
  (Sub.conditions (Subtype.val levels(H,s) n) p (at₀(H,(n:ℤ)) I))

local notation "cap₀(" I "," n ")" => (fun _ : I => ((0,-(n:ℝ)) : Label))
local notation "post(" H "," p "," s ")" =>
  (LogVolume.vol (ConvexLogVolume.toLogVolume H) (Matrix.bordered p) (Sum.elim 0 s) -
    ∑ j, Prod.snd (s j))
variable (c : ℝ≥0)

omit [Fintype J] in
theorem path_zero (v : ℝ≥0) : path (0 : J → Label) v = 0 := by
  funext j
  exact Prod.ext (smul_zero _) rfl

omit [Fintype I] in
theorem path_cap (v : ℝ≥0) : path cap₀(I,n) v = cap₀(I,n) := by
  funext j
  exact Prod.ext (smul_zero _) rfl

theorem at_cut [DecidableEq I] [DecidableEq J] :
    dim₀(J₀,p,s,c) =
    post(J₀,(Matrix.fromRows 1 p),(Sum.elim (c • s) cap₀(I,n))) -
      post(J₀,(1 : Matrix J J O),(c • s)) := by
  rw [ball_eq_box (ι := I),show (fun _ : I => at₀(J₀,(n:ℤ)) Unit) =
    (fun i => J₀.lattice (cap₀(I,n) i)) by simp [ball_eq_lattice],
    conditions_inf_box,conditions_ball,conditions_ball]

variable [DecidableEq I]

theorem post_path (t : I → Label) (v : ℝ≥0) :
    post(J₀,p,(path t v)) = J₀.vol p.bordered (path (Sum.elim 0 t) v) - ∑ j, (t j).2 := by
  rw [path_sum,path_zero]
  rfl

theorem post_continuous (t : I → Label) :
    Continuous (fun v => post(J₀,p,(path t v))) := by
  simp_rw [post_path]
  exact (volume_continuous J₀ _ _ p.bordered_mulVec_surjective).sub continuous_const

include small avg in
theorem post_avg (t : I → Label) :
    post(M₀,p,t) = ∫ v, post(J₀,p,(path t v)) ∂ρ := by
  simp_rw [post_path]
  rw [integral_sub (volume_integrable J₀ _ _ small p.bordered_mulVec_surjective)
    (integrable_const _),integral_const,probReal_univ,one_smul]
  exact congrArg (· - ∑ i, (t i).2)
    (averaged J₀ _ _ small avg p.bordered_mulVec_surjective)

end HeightGeometry.Scales
