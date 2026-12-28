import AreaGeometry

/-!
# A measurement that is intrinsic to the forward labels

A difference of two areas does not depend on which
frames produce the forward labels. All such differences
still determine the whole marked rank geometry.
-/

noncomputable section
open MeasureTheory Discrete Discrete.PartitionProfile ValuedModule Gaussian
  MetricLattice RankModule Matrix Set

namespace HeightGeometry.Windows
variable {K : Type} [Field K]
  (J : GaussianLogVolume K) (J' : GaussianLogVolume K)

local notation "V" => ((Site →₀ ℝ) × ℝ)

def sameDifferences (J J' : GaussianLogVolume K) : Prop :=
  ∀ {I R : Type} [Fintype I] [Fintype R] [DecidableEq R] (A : Matrix R I K)
    (g : I → LocalPerm) (x : I → V) (a b : ℝ), a ≤ b →
    area J A g x a b - area J A g x a a =
    area J' A g x a b - area J' A g x a a

theorem frame_independent {I R : Type} [Fintype I] [Fintype R] [DecidableEq R]
    (A : Matrix R I K) {g h : I → LocalPerm} {x y : I → V}
    (same : frames g x = frames h y) {a b : ℝ} (le : a ≤ b) :
    area J A g x a b - area J A g x a a =
      area J A h y a b - area J A h y a a := by
  rw [area_change A J g x le,area_change A J h y le,same]

theorem differences_iff_areas :
    sameDifferences J J' ↔ sameAreas J J' := by
  classical
  constructor
  · intro h
    refine (area_iff_rank J J').mpr ?_
    intro I R _ _ A p
    obtain ⟨g,x,rfl⟩ := exists_frames p
    have e : profile J A (frames g x) 0 = profile J' A (frames g x) 0 := by
      refine tendsto_nhds_unique ((area_reads_rank A J g x 0).congr' ?_)
        (area_reads_rank A J' g x 0)
      filter_upwards [self_mem_nhdsWithin] with s lt
      rw [h A g x s 0 (le_of_lt lt)]
    simpa [profile] using e
  intro h I R _ _ _ A g x a b le
  rw [h A g x a b le,h A g x a a le_rfl]

theorem differences_iff_geometry : sameDifferences J J' ↔
    ∃! f : J.model.M.Hom J'.model.M, PreservesSteps (J := J) (J' := J') f :=
  (differences_iff_areas J J').trans (area_iff_marked_map J J')

end HeightGeometry.Windows
