import TwoReferences
import ClosedRanks

/-!
# Recovering the closed ranks by one-sided differences

The value at a tie comes from the left. A measurement
at two levels and one at a repeated level suffice.
-/

noncomputable section
open ValuedModule Matrix MetricLattice ValuedLattice Set Gaussian Gaussian.ConvexLogVolume
  Discrete Discrete.PartitionProfile PlaceModule RankModule Filter Topology MeasureTheory
open scoped NNReal

namespace HeightGeometry.Windows
variable {O I R : Type} [CommRing O] [Fintype I] [Fintype R]
  {P : PlaceModule O} (A : Matrix R I O)
variable (J : GaussianLogVolume O)
local notation "V" => ((Site →₀ ℝ) × ℝ)
variable (g : I → LocalPerm) (x : I → V)

variable [DecidableEq R]

theorem area_reads_rank (t : ℝ) :
    Tendsto (fun s => (Fintype.card R : ℝ) -
      (area J A g x s t - area J A g x s s)/(t-s))
      (𝓝[<] t) (𝓝 (profile J A (frames g x) t)) := by
  refine (rank_from_price A J (frames g x) t).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s lt
  rw [area_change A J g x (show s ≤ t from le_of_lt lt),sub_div (↑(Fintype.card R) * (t-s)),
    mul_div_cancel_right₀ _ (sub_pos.mpr lt).ne']
  ring

theorem same_ranks {J' : GaussianLogVolume O} {h : I → LocalPerm} {y : I → V}
    (eq : ∀ a b, a ≤ b → area J A g x a b = area J' A h y a b) (t : ℝ) :
    profile J A (frames g x) t = profile J' A (frames h y) t := by
  refine tendsto_nhds_unique ((area_reads_rank A J g x t).congr' ?_)
    (area_reads_rank A J' h y t)
  filter_upwards [self_mem_nhdsWithin] with s lt
  rw [eq s t (le_of_lt lt),eq s s le_rfl]

theorem same_volume {J' : GaussianLogVolume O} {h : I → LocalPerm} {y : I → V}
    (onto : Function.Surjective A.mulVec)
    (eq : ∀ a b, a ≤ b → area J A g x a b = area J' A h y a b) :
    J.vol A (frames g x) = J'.vol A (frames h y) :=
  volume_eq_of_ranks A J _ onto (same_ranks A J g x eq)

end HeightGeometry.Windows
