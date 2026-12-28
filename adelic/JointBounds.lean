import BoxSums

/-!
# Joint bounds without a choice of height

First select the presentations. Add all the signed differences
before the evaluation. This enforces a common height even for
terms on different subspaces.
-/

noncomputable section
open NumberField Discrete ValuedModule GaussianModel GaussianModel.Definable
  FreeAbelianGroup AdelicModel RankModule Finset IsDedekindDomain Filter Topology
open scoped NNReal

namespace HeightGeometry.Prices

variable {K : Type} [Field K] [NumberField K] (J : Gaussian.LocalLogVolumeFamily K)

local notation "L₀" => (J.localLattices : GlobalLattices J.model)
local notation "D₀" => J.model.Definable
variable {ι I : Type} [Fintype ι] [Fintype I]
variable {η₀ : J.model.Definable → ℝ} (base : Allowed J.localLattices η₀)
  {B : I → J.model.M.Sub ι}

theorem joint_bound (l : ι → ℝ) (inside : ∀ i, IsDefinableFrom J.model.steps (B i)) (b : ℝ) :
    (∀ η, ∀ h : Allowed L₀ η, (∑ i, (realize J h).boxDeg l (B i)) ≤ b) ↔
    ∀ P : ∀ i, {P : (realize J base).Presentation (B i) // P.FitsIn l},
      supportValue (equations L₀) (∑ i, difference (P i).1) + ∑ i, fixed (P i).1 ≤ b := by
  constructor
  · intro cap P
    obtain ⟨η,h,hit⟩ := realize_extreme J (∑ i, difference (P i).1)
    rw [← hit]
    exact (box_sum_iff J base h l inside b).mp (cap η h) P
  intro cap η h
  apply (box_sum_iff J base h l inside b).mpr
  intro P
  exact (add_le_add_left (supports_bound J h _) _).trans (cap P)

theorem strict_joint_bound (l : ι → ℝ) (inside : ∀ i, IsDefinableFrom J.model.steps (B i)) (b : ℝ) :
    (∃ η, ∃ h : Allowed L₀ η, b < ∑ i, (realize J h).boxDeg l (B i)) ↔
    ∃ P : ∀ i, {P : (realize J base).Presentation (B i) // P.FitsIn l},
      b < supportValue (equations L₀) (∑ i, difference (P i).1) + ∑ i, fixed (P i).1 := by
  simpa only [not_forall,not_le] using not_congr (joint_bound J base l inside b)

end HeightGeometry.Prices
