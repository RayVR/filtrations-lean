import PricedModel

/-!
# Infinitely many choices on one family over each number field

The upper bound on each generating step leaves a margin
of half the logarithm of two in one common family.
-/

noncomputable section
open NumberField ValuedModule RankModule Matrix Discrete Gaussian
open GaussianModel.Definable GlobalLattices
open scoped NNReal
namespace HeightGeometry.Prices
variable (K : Type) [Field K] [NumberField K]
local notation "room₀" => (Real.log 2 / 2)

open Scales

theorem free_directions :
    ∃ F : LocalLogVolumeFamily K, ∃ η, Allowed F.localLattices η ∧
      (∀ {H : Type} [Fintype H] (V : H → F.model.steps),
        η (box V) ≤ Fintype.card H*(Real.log 2-room₀)) ∧
      ∃ X Y : ℕ → F.model.M.Sub Unit,
        (∀ i, X i ⊓ Y i = ⊥) ∧
        (∀ i, ∀ {H : Type} [Fintype H] (U : F.model.M.Sub H),
          (U ⊓ (X i).pow H) ⊔ (U ⊓ (Y i).pow H) = U) ∧
        (∀ i, ∀ g : LocalPerm, (F.model.action (PartitionProfile.Symmetry.ofLocalPerm g)).app (X i) = X i) ∧
        (∀ i j, i ≠ j → dim (X i ⊓ X j) = 0) ∧
        (∀ i, 0 < dim (X i)) ∧
        ∀ i, ∀ C : Sublattice (F.model.M.Sub Unit), IsClosed (C : Set (F.model.M.Sub Unit)) →
          (∀ ξ, (F.model.filtration (PartitionProfile.ofCoeffs ξ)).StepsIn C) → X i ∈ C := by
  obtain ⟨ρ,s,l,p,a⟩ := infinite_scales
  obtain ⟨F,η,ok,cap,law⟩ := priced_model s l K
  obtain ⟨f,inj,positive⟩ := scaled_atoms (positive_factor F.toGaussianLogVolume) a
  obtain ⟨X,Y,x,y,z,m,d,vis⟩ := Frame.central_atoms _ (realize F ok) (law ok) f inj
  have e : (1-MeasureTheory.Measure.real (ρ : MeasureTheory.Measure ℝ≥0) {0})*Real.log 2 =
      Real.log 2 - room₀ := by rw [p]; ring
  rw [e] at cap
  exact ⟨F,η,ok,cap,X,Y,x,y,z,d,(fun i => (positive i).trans_eq (m i).symm),vis⟩

end HeightGeometry.Prices
