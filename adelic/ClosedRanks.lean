import MixedCoarea

/-!
# Recovery at ties

The step at a threshold contains the level of equality.
Continuity from the left identifies its image dimension
from a one-sided difference of log volumes.
-/

noncomputable section
open ValuedModule Matrix MetricLattice ValuedLattice Set Gaussian Gaussian.ConvexLogVolume
  Discrete Discrete.PartitionProfile PlaceModule RankModule Filter Topology MeasureTheory
open scoped NNReal

namespace HeightGeometry.Windows
variable {O I R : Type} [CommRing O] [Fintype I] [Fintype R]
  {P : PlaceModule O} (A : Matrix R I O)
variable (J : GaussianLogVolume O) (p : I → Label)
local notation "B" => J.placeModule.ball
local notation "D" => domain J.toConvexLogVolume p


theorem step_left (u : Label) (t : ℝ) :
    ContinuousWithinAt (fun s : ℝ => J.step ((-s) +ᵥ u)) (Iio t) t := by
  have anti : Antitone (fun s : ℝ => J.step ((-s) +ᵥ u)) := by
    intro a b le
    exact J.monotone_step u.1 (add_le_add_right (neg_le_neg le) u.2)
  apply anti.continuousWithinAt_Iio_of_iInf_le
  apply J.le_step
  intro β lt
  have w : u.2 - β ∈ Iio t := by
    change u.2 + -t < β at lt
    rw [mem_Iio]
    linarith
  have e : J.step ((-(u.2 - β)) +ᵥ u) = J.step (u.1,β) := by
    rw [Label.vadd_def]
    ring_nf
  exact (biInf_le _ w).trans_eq e

theorem rank_left (t : ℝ) : ContinuousWithinAt (profile J A p) (Iio t) t := by
  let u := fun t : ℝ => fun i => J.step ((-t) +ᵥ p i)
  have h : Tendsto u (𝓝[<] t) (𝓝 (u t)) :=
    tendsto_pi_nhds.mpr fun i => step_left J (p i) t
  have k : Continuous (fun X : I → J.placeModule.genericFibre.Sub Unit =>
      dim ((Sub.box X).map A)) := by
    unfold dim Sub.map
    fun_prop
  exact k.continuousAt.tendsto.comp h

variable [DecidableEq R]

theorem rank_from_price (t : ℝ) :
    Tendsto (fun s => (excess J A p s - excess J A p t)/(t-s))
      (𝓝[<] t) (𝓝 (profile J A p t)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (rank_left A J p t) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s lt
    exact (le_div_iff₀' (sub_pos.mpr lt)).mpr ((secants A J p) lt).1
  filter_upwards [self_mem_nhdsWithin] with s lt
  exact (div_le_iff₀' (sub_pos.mpr lt)).mpr ((secants A J p) lt).2

theorem ranks_of_prices {J' : GaussianLogVolume O} {q : I → Label}
    (h : ∀ t, excess J A p t = excess J' A q t) (t : ℝ) :
    profile J A p t = profile J' A q t := by
  have e := rank_from_price A J p t
  rw [funext h] at e
  exact tendsto_nhds_unique e (rank_from_price A J' q t)

end HeightGeometry.Windows
