import EventComplements

/-!
# Countable unions in a closed family of events

Take the limits of the finite joins and the opposite meets.
Their masses converge to the probabilities of the union and
its complement. Order gives the two event identities.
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
include h
include top bot one closed

theorem countable_union (f g : ℕ → L) (x : ∀ i, f i ∈ D) (y : ∀ i, g i ∈ D)
    (eq : ∀ i, E (g i) =ᵐ[P] (E (f i))ᶜ) :
    ∃ X Y : L, X ∈ D ∧ Y ∈ D ∧ E X =ᵐ[P] (⋃ i, E (f i)) ∧ E Y =ᵐ[P] (⋃ i, E (f i))ᶜ := by
  let s (u : Finset ℕ) := u.sup f
  let t (u : Finset ℕ) := u.inf g
  let U (u : Finset ℕ) := ⋃ i ∈ u, E (f i)
  have a (u : Finset ℕ) : s u ∈ D :=
    Finset.sup_mem (D : Set L) bot (fun _ h _ k => D.sup_mem h k) u f (fun i _ => x i)
  have b (u : Finset ℕ) : t u ∈ D :=
    Finset.inf_mem (D : Set L) top (fun _ h _ k => D.inf_mem h k) u g (fun i _ => y i)
  have r (u) : E (s u) =ᵐ[P] U u := h.finite_union bot _ _ x
  have p (u) : E (t u) =ᵐ[P] (U u)ᶜ := by
    filter_upwards [h.finite top one g u (fun i _ => y i),ae_all_iff.mpr eq] with ω e e'
    apply e.trans
    simp only [mem_iInter,U,mem_compl_iff,mem_iUnion,not_exists]
    exact forall_congr' fun i => forall_congr' fun _ => e' i
  have ms : Monotone s := Finset.monotone_sup f
  have mt : Antitone t := Finset.antitone_inf g
  obtain ⟨X,hX⟩ := exists_tendsto_of_monotone ms (fun i => val_mono (show s i ≤ ⊤ from le_top))
  obtain ⟨Y,hY⟩ := exists_tendsto_of_antitone mt (fun i => val_mono (show ⊥ ≤ t i from bot_le))
  have xx := closed.mem_of_tendsto hX (Eventually.of_forall a)
  have yy := closed.mem_of_tendsto hY (Eventually.of_forall b)
  have mU (u) : MeasurableSet (U u) :=
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => h.1 _
  have inc : Monotone U := fun _ _ le => iUnion₂_mono' (fun i hi => ⟨i,le hi,Subset.rfl⟩)
  have l : Tendsto (fun u => P.real (U u)) atTop (𝓝 (P.real (⋃ u, U u))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop inc)
  refine ⟨X,Y,xx,yy,?_⟩
  rw [iUnion_eq_iUnion_finset]
  constructor
  · symm
    apply event_eq _ _ (MeasurableSet.iUnion mU)
    · have sub (u) : U u ≤ᵐ[P] E X := by
        filter_upwards [r u,h.mono (a u) xx (ms.ge_of_tendsto hX u)] with ω e j
        exact fun g => j (e.mpr g)
      filter_upwards [ae_all_iff.mpr sub] with ω hx
      exact fun w => (mem_iUnion.mp w).elim fun u g => hx u g
    rw [h.mass xx]
    refine tendsto_nhds_unique (l.congr fun u => ?_) (continuous_val.tendsto X |>.comp hX)
    exact (measureReal_congr (r u).symm).trans (h.mass (a u))
  apply event_eq _ _ (h.1 Y)
  · have sub (u) : E Y ≤ᵐ[P] (U u)ᶜ := by
      filter_upwards [p u,h.mono yy (b u) (mt.le_of_tendsto hY u)] with ω e j
      exact fun g => e.mp (j g)
    filter_upwards [ae_all_iff.mpr sub] with ω hy
    exact fun w g => (mem_iUnion.mp g).elim fun u e => hy u w e
  rw [h.mass yy,measureReal_compl (MeasurableSet.iUnion mU),probReal_univ]
  refine tendsto_nhds_unique (continuous_val.tendsto Y |>.comp hY)
    ((l.const_sub 1).congr fun u => ?_)
  rw [← probReal_univ (μ := P),← measureReal_compl (mU u)]
  exact (measureReal_congr (p u).symm).trans (h.mass (b u))

end HeightGeometry.FlatLaw.Law
