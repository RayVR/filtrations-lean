import EventComplements

/-!
# Visibility is closed in the rank metric

A rank approximation with summable errors gives eventual
pointwise agreement outside a null set. A countable union
of countable intersections represents the limit.
-/

noncomputable section
open MeasureTheory MetricLattice ValuedLattice CompleteMetricLattice
  Filter Topology Set
open scoped ENNReal NNReal

namespace HeightGeometry.FlatLaw.Law
variable {L : Type*} [CompleteMetricLattice L] {D : Sublattice L}
  {Ω : Type*} [MeasurableSpace Ω] {E : L → Set Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] (h : Law D P E)
  (closed : IsClosed (D : Set L)) (top : ⊤ ∈ D) (bot : ⊥ ∈ D)
  (one : val (⊤ : L) = 1)
  {X Y : L} {S : Set Ω}

variable {T : Type*} [MeasurableSpace T] (f : Ω → T)

include h

theorem distance {U V : L} (u : U ∈ D) (v : V ∈ D) :
    P.real (symmDiff (E U) (E V)) = dist U V := by
  rw [symmDiff_eq_sup_sdiff_inf,measureReal_sdiff inf_le_sup
    ((h.1 U).inter (h.1 V)),MetricLattice.dist_eq]
  rw [← measureReal_congr (h.sup u v),← measureReal_congr (h.inf u v),
    h.mass (D.sup_mem u v),h.mass (D.inf_mem u v)]

include closed in
theorem visible_lattice :
    ∃ C : Sublattice L, IsClosed (C : Set L) ∧
      ∀ U, U ∈ C ↔ U ∈ D ∧ (∃ B : Set T, MeasurableSet B ∧ E U =ᵐ[P] f ⁻¹' B) := by
  let W : Set L := {U | U ∈ D ∧ (∃ B : Set T, MeasurableSet B ∧ E U =ᵐ[P] f ⁻¹' B)}
  have sup : ∀ U ∈ W, ∀ V ∈ W, U ⊔ V ∈ W := by
    rintro U ⟨u,B,b,p⟩ V ⟨v,C,c,q⟩
    refine ⟨D.sup_mem u v,B ∪ C,b.union c,?_⟩
    filter_upwards [h.sup u v,p,q] with ω r s t
    exact r.trans (or_congr s t)
  have inf : ∀ U ∈ W, ∀ V ∈ W, U ⊓ V ∈ W := by
    rintro U ⟨u,B,b,p⟩ V ⟨v,C,c,q⟩
    refine ⟨D.inf_mem u v,B ∩ C,b.inter c,?_⟩
    filter_upwards [h.inf u v,p,q] with ω r s t
    exact r.trans (and_congr s t)
  refine ⟨⟨W,sup,inf⟩,?_,fun _ => Iff.rfl⟩
  change IsClosed W
  apply isClosed_of_closure_subset
  intro U u
  have e : U ∈ D := closure_minimal (show W ⊆ D from fun _ w => w.1) closed u
  choose Z z d using fun n : ℕ => Metric.mem_closure_iff.mp u ((1/2:ℝ)^n) (by positivity)
  choose B b p using fun n => (z n).2
  let R (n : ℕ) := symmDiff (E U) (E (Z n))
  have m (n : ℕ) : P (R n) ≤ ENNReal.ofReal ((1/2:ℝ)^n) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _),← Measure.real_def,
      h.distance e (z n).1]
    exact ENNReal.ofReal_le_ofReal (d n).le
  have k : (∑' n, P (R n)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (f := fun n => P (R n)) (g := fun n => ENNReal.ofReal ((1/2:ℝ)^n)) m)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  refine ⟨e,⋃ n, ⋂ j ≥ n, B j,MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => b j,?_⟩
  filter_upwards [ae_all_iff.mpr p,ae_eventually_notMem k] with ω a r
  have eq : ∀ᶠ n in atTop, ω ∈ E U ↔ f ω ∈ B n := by
    filter_upwards [r] with n nr
    exact Iff.trans ⟨fun w => Classical.byContradiction fun x => nr (.inl ⟨w,x⟩),
      fun w => Classical.byContradiction fun x => nr (.inr ⟨w,x⟩)⟩ (a n)
  simp only [mem_preimage,mem_iUnion,mem_iInter,← eventually_atTop]
  exact ⟨fun q => eq.mono fun _ i => i.mp q,fun v =>
    (eq.and v).exists.elim fun _ w => w.1.mpr w.2⟩

end HeightGeometry.FlatLaw.Law
