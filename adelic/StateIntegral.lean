import OppositeSteps

/-!
# Integrated dimension of the shared state

The state is the intersection of the two image spaces.
Each side contributes a signed integral. Opposite
thresholds cancel the reference rank almost everywhere.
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

variable (q : I → Label)

def shared (J : GaussianLogVolume O) (A : Matrix R I O) (p q : I → Label) (t : ℝ) :=
  imageAt J A p t ⊓ imageAt J A q (-t)

theorem shared_rank (t : ℝ)
    (full : imageAt J A p t ⊔ imageAt J A q (-t) = ⊤) :
    dim (shared J A p q t) = profile J A p t + profile J A q (-t) - Fintype.card R := by
  have h := val_sup_add_val_inf (imageAt J A p t) (imageAt J A q (-t))
  rw [full] at h
  change dim (⊤ : J.placeModule.genericFibre.Sub R) + dim (shared J A p q t) =
    profile J A p t + profile J A q (-t) at h
  rw [dim_top] at h
  linarith only [h]

theorem shared_integral (onto : Function.Surjective A.mulVec)
    (full : ∀ᵐ t, imageAt J A p t ⊔ imageAt J A q (-t) = ⊤) :
    Integrable (fun t => dim (shared J A p q t)) ∧
      (∫ t, dim (shared J A p q t)) = J.vol A p + J.vol A q := by
  obtain ⟨hp,ep⟩ := coarea A J p onto
  obtain ⟨hq,eq⟩ := coarea A J q onto
  have z : ∀ᵐ t : ℝ, t ≠ 0 := by
    exact ae_iff.mpr (by simp)
  have e : (fun t => dim (shared J A p q t)) =ᵐ[volume]
      fun t => centered (Fintype.card R) (profile J A p) t +
        centered (Fintype.card R) (profile J A q) (-t) := by
    filter_upwards [full,z] with t h n
    rw [shared_rank A J p q t h,centered,centered]
    rcases n.lt_or_gt with lt|lt
    · rw [ite_eq_left lt.le,ite_eq_right (by linarith : ¬ -t ≤ 0)]
      ring
    rw [ite_eq_right lt.not_ge,ite_eq_left (by linarith : -t ≤ 0)]
    ring
  refine ⟨(hp.add hq.comp_neg).congr e.symm,?_⟩
  rw [integral_congr_ae e,integral_add hp hq.comp_neg,integral_neg_eq_self,ep,eq]

local notation "V" => ((Site →₀ ℝ) × ℝ)

theorem opposite_integral (onto : Function.Surjective A.mulVec)
    (g : I → LocalPerm) (x : I → V) :
    Integrable (fun t => dim (shared J A (frames g x) (frames g (-x)) t)) ∧
      (∫ t, dim (shared J A (frames g x) (frames g (-x)) t)) =
        J.vol A (frames g x) + J.vol A (frames g (-x)) :=
  shared_integral A J _ _ onto (.of_forall (cover A J g x onto))

end HeightGeometry.Windows
