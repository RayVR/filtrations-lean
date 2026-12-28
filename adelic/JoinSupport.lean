import Mathlib
import JoinSegment

/-!
# Continuous support functions on a test space

Each label has a continuous linear evaluation. The support
of a list is the pointwise maximum of its evaluations.
-/

noncomputable section
open MetricLattice ValuedLattice Set Filter Topology

namespace HeightGeometry.Joins
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {L : Type*} [Lattice L] [MetricLattice L] {u : E → L} {p : E →ₗ[ℝ] ℝ}

variable {T : Type} [TopologicalSpace T] (q : E →ₗ[ℝ] C(T,ℝ))

theorem attains (f : I → ℝ) : ∃ i, supAll f = f i := by
  obtain ⟨i,_,eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  exact ⟨i,eq⟩

theorem supAll_add (f : I → ℝ) (a : ℝ) :
    supAll (fun i => f i+a) = supAll f+a :=
  (Finset.sup'_add _ _ _ _).symm

theorem supAll_mul (f : I → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    supAll (fun i => a*f i) = a*supAll f := by
  apply le_antisymm (upper fun i => mul_le_mul_of_nonneg_left (member f i) ha)
  obtain ⟨i,e⟩ := attains f
  rw [e]
  exact member (fun j => a*f j) i

/-- Support of a finite list on a space of directions. -/
def roof (A : I → E) : C(T,ℝ) := supAll (q ∘ A)

/-- Support of the segment from the origin to the given label. -/
def hinge (x : E) : C(T,ℝ) := 0 ⊔ q x

theorem roof_apply (A : I → E) (z : T) :
    roof q A z = supAll (fun i => q (A i) z) := by
  refine le_antisymm ?_ (upper fun i => (member (q ∘ A) i) z)
  exact Finset.sup'_induction Finset.univ_nonempty (q ∘ A) (p := fun g : C(T,ℝ) => g z ≤ supAll (fun i => q (A i) z))
    (fun _ hf _ hg => sup_le hf hg) (fun i _ => member (fun j => q (A j) z) i)

theorem hinge_apply (x : E) (z : T) : hinge q x z = max 0 (q x z) := rfl

theorem hinge_scale (x : E) {a : ℝ} (ha : 0 ≤ a) : hinge q (a • x) = a • hinge q x := by
  ext z
  simp only [hinge_apply,map_smul,ContinuousMap.smul_apply,smul_eq_mul,mul_max_of_nonneg _ _ ha,
    mul_zero]

theorem roof_segment (A : I → E) (x : E) :
    roof q (Sum.elim A fun i => A i+x) = roof q A+hinge q x := by
  unfold roof
  rw [combine]
  change roof q A ⊔ roof q (fun i => A i+x) = roof q A+hinge q x
  ext z
  simp only [ContinuousMap.sup_apply,roof_apply,map_add,ContinuousMap.add_apply,supAll_add,
    hinge_apply,add_max,add_zero]

end HeightGeometry.Joins
