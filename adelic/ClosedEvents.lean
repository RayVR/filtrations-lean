import CoefficientFlat

/-!
# A closed distributive lattice for the events in a frame

A step at the opposite threshold may overlap the
original step. Its limit from the strict side avoids
this problem. The limit belongs to the closed lattice.
-/

noncomputable section
open MeasureTheory MetricLattice CompleteMetricLattice RealFiltration
  Filter Topology Set Discrete Discrete.PartitionProfile CatZeroCone RankModule
open scoped ENNReal NNReal RealInnerProductSpace CatZeroCone

namespace HeightGeometry.Frame

theorem closed_lattice {L : Type*} [CompleteMetricLattice L] (D : Sublattice L)
    (h : D.IsDistributive) :
    ∃ C : Sublattice L, D ≤ C ∧ IsClosed (C : Set L) ∧ C.IsDistributive := by
  let s : Set L := D
  let C : Sublattice L := ⟨closure s,
    fun _ a _ b => map_mem_closure₂ continuous_sup a b (fun _ u _ v => D.sup_mem u v),
    fun _ a _ b => map_mem_closure₂ continuous_inf a b (fun _ u _ v => D.inf_mem u v)⟩
  refine ⟨C,fun _ hx => subset_closure hx,isClosed_closure,?_⟩
  intro X a Y b Z c
  have p : (X,Y,Z) ∈ closure (s ×ˢ (s ×ˢ s)) := by
    rw [closure_prod_eq,closure_prod_eq]
    exact ⟨a,b,c⟩
  let f (t : L × L × L) := t.1 ⊓ (t.2.1 ⊔ t.2.2)
  let g (t : L × L × L) := (t.1 ⊓ t.2.1) ⊔ (t.1 ⊓ t.2.2)
  have k : closure (s ×ˢ (s ×ˢ s)) ⊆ {t | f t = g t} :=
    closure_minimal (fun t ht => h _ ht.1 _ ht.2.1 _ ht.2.2)
      (isClosed_eq (by unfold f; fun_prop) (by unfold g; fun_prop))
  exact k p

variable {K : Type} [Field K] (G : GaussianModel K)

theorem closed_events :
    ∃ D : Sublattice (G.M.Sub Unit), D.IsDistributive ∧
      IsClosed (D : Set (G.M.Sub Unit)) ∧ ⊤ ∈ D ∧ ⊥ ∈ D ∧
      ∀ ξ, (G.filtration (ofCoeffs ξ)).StepsIn D := by
  obtain ⟨S,h,_,inside⟩ := (coefficient_flat G).exists_isDistributive
  obtain ⟨D,incl,closed,dis⟩ := closed_lattice S h
  have all (ξ) : (G.filtration (ofCoeffs ξ)).StepsIn D :=
    fun b => incl (inside _ ⟨ξ,rfl⟩ b)
  have z : (0 : RealFiltration (G.M.Sub Unit)).StepsIn D := by
    simpa only [ofCoeffs_zero,G.filtration_zero] using all 0
  exact ⟨D,dis,closed,by simpa only [step_zero,le_refl,ite_true] using! z 0,
    by simpa [step_zero,not_le.mpr (show (0:ℝ)<1 from one_pos)] using! z 1,all⟩

end HeightGeometry.Frame
