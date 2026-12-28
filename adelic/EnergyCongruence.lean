import EntropyDegrees

/-!
# Only admissible entries affect the transform
-/

noncomputable section
open CatZeroCone CatZeroCone.Ultralimit Filter Topology RealFiltration
  MetricLattice Finset
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

variable {L : Type*} [CompleteMetricLattice L]
local notation "U" => (hyperfilter ℕ)
local notation "V" => Ultrapower (RealFiltration L)

variable {D : Set L} {g : ℕ → L → ℝ} {b : ℝ}
  {p : Ultrapower (RealFiltration L)}

theorem rank_congr (top : ⊤ ∈ D) {g' : ℕ → L → ℝ}
    (same : ∀ k A, A ∈ D → g k A = g' k A) :
    rankValue D g = rankValue D g' := by
  unfold rankValue
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq,RankBound]
  apply forall_congr' fun m => forall_congr' fun R => forall_congr' fun _ =>
    forall_congr' fun ε => forall_congr' fun _ => ?_
  apply Filter.eventually_congr
  filter_upwards with k
  refine forall_congr' fun A => forall_congr' fun mem => ?_
  have eq : (∑ j ∈ range (2*R), (2*m*g k (A j) - (2*((R:ℝ)-j)-1)*val (A j))) =
      ∑ j ∈ range (2*R), (2*m*g' k (A j) - (2*((R:ℝ)-j)-1)*val (A j)) := by
    apply sum_congr rfl
    intro j hj
    rw [same k _ (mem j hj)]
  rw [eq,same k _ top]

open NumberField FiltrationCone IsDedekindDomain ValuedModule

theorem height_by_energy {K : Type} [Field K] [NumberField K]
    {X : FiltrationCone K} (x : X) (c : ℝ) :
    HeightLE x c ↔ ∀ t : ℝ, 0 < t → ‖x‖^2 - arithmeticEnergy x t ≤ 2*t*c := by
  let z := (0 : HeightOneSpectrum (𝓞 K) → X)
  have zero : Rate.test NNReal.factorial_pos ∅ z = 0 := by ext y; simp [Rate.test]
  have inst : IsLocalSum 0 (Rate.test NNReal.factorial_pos ∅ z) := by rw [zero]; infer_instance
  simpa only [zero,Pi.zero_apply,sub_zero,AdelicModel.adelicDeg,GlobalLattices.pair,sum_empty,
    add_zero,arithmeticEnergy,arithmeticTable,Degree.tilt] using!
      Rate.absolute_from_ranks (Λ := 0) ∅ z x c

end HeightGeometry
