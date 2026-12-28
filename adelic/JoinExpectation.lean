import HingeLaw

/-!
# The expected maximum of any finite list

The two-column formula determines every finite join if the
tests are evaluations of a random linear form with one
constant coordinate. No independence assumption is needed.
-/

noncomputable section
open MetricLattice ValuedLattice Set Filter Topology MeasureTheory

namespace HeightGeometry.Joins
variable {I J X : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype X]
  {L : Type*} [Lattice L] [MetricLattice L]

local notation "Vec" => (X → ℝ)
local notation "Dir" => (Subtype (· ∈ Metric.sphere (0 : X → ℝ) 1))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

variable {u : (X → ℝ) → L} {p : (X → ℝ) →ₗ[ℝ] ℝ}

theorem continuous_sup {S : Type*} [TopologicalSpace S] (f : I → S → ℝ)
    (c : ∀ i, Continuous (f i)) :
    Continuous fun y => supAll (fun i => f i y) := by
  have eq : (fun y => supAll fun i => f i y) = supAll f := by
    funext y
    exact (Finset.sup'_apply Finset.univ_nonempty f y).symm
  rw [eq]
  exact Continuous.finset_sup' Finset.univ_nonempty (fun i _ => c i)

theorem expected_maximum (h : ConvexJoins u p) {Y : Ω → X → ℝ}
    (hy : Measurable Y) (iy : ∀ x, Integrable (fun ω => x ⬝ᵥ Y ω) P)
    {e : X → ℝ} (anchor : ∀ ω, e ⬝ᵥ Y ω = 1)
    (pair : ∀ x, val (u 0 ⊔ u x) = ∫ ω, max 0 (x ⬝ᵥ Y ω) ∂P)
    (A : I → Vec) :
    val (supAll (u ∘ A)) = ∫ ω, supAll (fun i => A i ⬝ᵥ Y ω) ∂P := by
  obtain ⟨μ,fin,eq,edge⟩ := sphere_measure h A
  let F (y : Vec) := supAll fun i => A i ⬝ᵥ y
  have mf : Continuous F := continuous_sup (fun i y => A i ⬝ᵥ y)
    (fun i => continuous_const.dotProduct continuous_id)
  refine eq.symm.trans (homogeneous iy anchor (fun x => (edge x).trans (pair x))
    hy F mf.measurable ?_)
  intro a ha v
  simp only [F,dotProduct_smul,smul_eq_mul,supAll_mul _ ha]

end HeightGeometry.Joins
