import FlatCells

/-!
# A probability space for a distributive sublattice

Give every lattice element a Boolean coordinate. For a
finite set of coordinate pairs, there is a probability
measure with the prescribed intersection masses. These
constraints are closed in the compact space of probability
measures on the Boolean cube. One measure meets them all.
-/

noncomputable section
open MeasureTheory ProbabilityTheory MetricLattice CompleteMetricLattice RealFiltration
  Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

universe u
namespace HeightGeometry.FlatLaw

variable {L : Type u} [CompleteMetricLattice L] {D : Sublattice L}
  {Ω : Type*} [MeasurableSpace Ω] {E : L → Set Ω}
  {V J A B : L}

/-- Pair masses suffice to identify the lattice operations almost surely. -/
def Law (D : Sublattice L) (P : Measure Ω) (E : L → Set Ω) : Prop :=
  (∀ A, MeasurableSet (E A)) ∧
  ∀ A ∈ D, ∀ B ∈ D, P.real (E A ∩ E B) = val (A ⊓ B)

theorem continuous_probability [TopologicalSpace Ω] [BorelSpace Ω]
    {S : Set Ω} (h : IsClopen S) :
    Continuous fun μ : ProbabilityMeasure Ω => (μ : Measure Ω).real S := by
  simpa only [BoundedContinuousFunction.indicator_apply,integral_indicator_one h.isClosed.measurableSet]
    using ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (BoundedContinuousFunction.indicator S h)

theorem compact_law [TopologicalSpace Ω] [BorelSpace Ω] [CompactSpace Ω] [T2Space Ω]
    (law : D.IsDistributive) (top : ⊤ ∈ D) (bot : ⊥ ∈ D) (one : val (⊤ : L) = 1)
    (full : ∀ V, ∃ ω, ∀ A, ω ∈ E A ↔ V ≤ A) (cl : ∀ A, IsClopen (E A)) :
    ∃ P : ProbabilityMeasure Ω, Law D P E := by
  have meas (A) : MeasurableSet (E A) := (cl A).isClosed.measurableSet
  let C (i : D × D) := {P : ProbabilityMeasure Ω |
    (P : Measure Ω).real (E i.1 ∩ E i.2) = val (i.1.val ⊓ i.2.val)}
  have closed (i) : IsClosed (C i) :=
    isClosed_eq (continuous_probability ((cl i.1).inter (cl i.2))) continuous_const
  have joint (s : Finset (D × D)) : (univ ∩ ⋂ i ∈ s, C i).Nonempty := by
    let U : Set L := (fun i : D × D => i.1.val) '' s ∪ (fun i : D × D => i.2.val) '' s
    have fin : U.Finite := (s.finite_toSet.image _).union (s.finite_toSet.image _)
    have sub : U ⊆ D := by
      rintro _ (⟨p,_,rfl⟩|⟨p,_,rfl⟩)
      · exact p.1.property
      exact p.2.property
    obtain ⟨μ,total,pairs⟩ := finite_law law full meas fin sub top bot
    have prob : IsProbabilityMeasure μ := ⟨by simpa [relVal,one,val_bot] using total⟩
    refine ⟨⟨μ,prob⟩,trivial,mem_iInter₂.mpr fun i hi => ?_⟩
    change μ.real (E i.1 ∩ E i.2) = _
    have eq := pairs i.1 i.1.property (.inl (.inl ⟨i,hi,rfl⟩)) i.2 i.2.property
      (.inl (.inr ⟨i,hi,rfl⟩))
    rw [measureReal_def,eq,ENNReal.toReal_ofReal (relVal_nonneg ..)]
    simp [relVal,val_bot]
  obtain ⟨P,_,mem⟩ := isCompact_univ.inter_iInter_nonempty C closed joint
  exact ⟨P,meas,fun A hA B hB => mem_iInter.mp mem (⟨A,hA⟩,⟨B,hB⟩)⟩

theorem representation (law : D.IsDistributive) (top : ⊤ ∈ D) (bot : ⊥ ∈ D)
    (one : val (⊤ : L) = 1) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : ProbabilityMeasure Ω)
      (E : L → Set Ω), Law D P E := by
  classical
  let ms : MeasurableSpace (L → Bool) := borel _
  let bs : BorelSpace (L → Bool) := ⟨rfl⟩
  let E (A : L) := {ω : L → Bool | ω A = true}
  have full (V : L) : ∃ ω, ∀ A, ω ∈ E A ↔ V ≤ A :=
    ⟨fun A => decide (V ≤ A),fun A => by simp [E]⟩
  have cl (A) : IsClopen (E A) :=
    (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply A)
  obtain ⟨P,hP⟩ := compact_law law top bot one full cl
  exact ⟨_,_,P,E,hP⟩

end HeightGeometry.FlatLaw
