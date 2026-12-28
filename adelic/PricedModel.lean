import InfiniteScales
import CentralAtoms

/-!
# One model with a positive margin and countably many summands

One half of the raw variance law is at zero. The remaining
mass lies at distinct positive points. Normalization rescales
the atoms and preserves their probabilities.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix Filter Topology
  Discrete Discrete.PartitionProfile Gaussian MeasureTheory ProbabilityTheory
open scoped NNReal House
namespace HeightGeometry.Scales
open Gaussian.ConvexLogVolume PlaceModule MetricLattice ValuedLattice

open GaussianModel.Definable Tower
variable {ρ : ProbabilityMeasure ℝ≥0}
  (small : ∀ᵐ v ∂(ρ : Measure ℝ≥0), v ≤ 1)
  (lower : Real.exp (-5) ≤ ∫ v, gap v ∂ρ)
  (K : Type) [Field K] [NumberField K]
local notation "atom" => (Measure.real (ρ : Measure ℝ≥0) {0})
local notation "rate" => ((1-atom)*Real.log 2)

include small lower in
theorem priced_model :
    ∃ F : LocalLogVolumeFamily K, ∃ η, Prices.Allowed F.localLattices η ∧
      (∀ {T : Type} [Fintype T] (V : T → F.model.steps), η (box V) ≤ Fintype.card T * rate) ∧
      ∀ {φ} (p : Prices.Allowed F.localLattices φ), FrameLaw (Prices.realize F p)
        (Frame.rescaled (dilate ρ F.normalizingFactor)) := by
  obtain ⟨L,avg⟩ := extend_integral ρ
  obtain ⟨μ,h⟩ := Slopes.exists_admissible K
  let F := integrated small avg h lower
  have le : rate ≤ Real.log 2 :=
    mul_le_of_le_one_left (Real.log_pos (by norm_num)).le (sub_le_self _ measureReal_nonneg)
  obtain ⟨η,ok,u⟩ := Prices.price_from_products rate F le
    (fun V => cheap_product small avg h lower V)
  refine ⟨F,η,ok,u,fun {_} p => (normalize_test F p).mpr ?_⟩
  intro ξ t
  simpa only [one_smul] using! raw_step small t (1:LocalPerm) ξ F.toGaussianLogVolume
    (fun g y r s => integrated_pair small avg g y r s h lower)

theorem scaled_atoms {c : ℝ≥0} (hc : 0 < c)
    (a : ∀ n : ℕ, 0 < (ρ : Measure ℝ≥0).real {(n:ℝ≥0)⁻¹}) :
    ∃ f : ℕ → ℝ≥0, Function.Injective f ∧ ∀ i, 0 < (dilate ρ c : Measure ℝ≥0).real {f i} := by
  let y := fun v : ℝ≥0 => c^2*v
  have e : Function.Injective y := fun _ _ k => mul_left_cancel₀ (pow_ne_zero _ hc.ne') k
  refine ⟨fun n : ℕ => y (n:ℝ≥0)⁻¹,
    fun _ _ eq => Nat.cast_injective (inv_injective (e eq)),fun n => ?_⟩
  have l : (dilate ρ c : Measure ℝ≥0) = (ρ : Measure ℝ≥0).map y := dilate_map c
  rw [l,Measure.real_def,Measure.map_apply (show Measurable y by unfold y; fun_prop)
    (measurableSet_singleton _),← Set.image_singleton,e.preimage_image]
  exact a n

end HeightGeometry.Scales
