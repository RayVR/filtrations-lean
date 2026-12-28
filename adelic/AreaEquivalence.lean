import AreaRanks
import ModelSweep

/-!
# Equivalence of three families of numerical data

The first uses the integral of a shared dimension.
The second uses just the image ranks of the marked
steps. The third uses log volumes on onto matrices.
-/

noncomputable section
open MeasureTheory Discrete Discrete.PartitionProfile ValuedModule Gaussian
  MetricLattice RankModule Matrix Set

namespace HeightGeometry.Windows
variable {K : Type} [Field K]
  (J : GaussianLogVolume K) (J' : GaussianLogVolume K)

local notation "V" => ((Site →₀ ℝ) × ℝ)

def sameAreas (J J' : GaussianLogVolume K) : Prop :=
  ∀ {I R : Type} [Fintype I] [Fintype R] [DecidableEq R] (A : Matrix R I K)
    (g : I → LocalPerm) (x : I → V) (a b : ℝ), a ≤ b → area J A g x a b = area J' A g x a b

def sameRanks (J J' : GaussianLogVolume K) : Prop :=
  ∀ {I R : Type} [Fintype I] [Fintype R] (A : Matrix R I K) (p : I → Label),
    cutRank J A p = cutRank J' A p

def sameVolumes (J J' : GaussianLogVolume K) : Prop :=
  ∀ {I R : Type} [Fintype I] [Fintype R] (A : Matrix R I K),
    Function.Surjective A.mulVec → ∀ p, J.vol A p = J'.vol A p

theorem areas_to_ranks (h : sameAreas J J') : sameRanks J J' := by
  classical
  intro I R _ _ A p
  obtain ⟨g,x,rfl⟩ := exists_frames p
  simpa [profile] using same_ranks A J g x (h A g x) 0

theorem ranks_to_volumes (h : sameRanks J J') : sameVolumes J J' :=
  fun _ onto _ => volume_eq_of_ranks _ _ _ onto fun _ => h _ _

theorem volumes_to_areas (h : sameVolumes J J') : sameAreas J J' := by
  intro I R _ _ _ A g x a b le
  have e (p : I → Label) (t : ℝ) : excess J A p t = excess J' A p t :=
    h A.bordered A.bordered_mulVec_surjective _
  rw [area_eq A J g x le,area_eq A J' g x le,e,e]

theorem area_iff_rank : sameAreas J J' ↔ sameRanks J J' :=
  ⟨areas_to_ranks J J',fun e => volumes_to_areas J J' (ranks_to_volumes J J' e)⟩

theorem area_iff_volume : sameAreas J J' ↔ sameVolumes J J' :=
  ⟨fun e => ranks_to_volumes J J' (areas_to_ranks J J' e),volumes_to_areas J J'⟩

end HeightGeometry.Windows
