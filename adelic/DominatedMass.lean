import Mathlib.MeasureTheory.Measure.Real

/-!
# A finitely additive mass dominated by a finite measure

Domination makes the mass continuous from below. This
gives countable additivity on the Borel sets.
-/

noncomputable section
open MeasureTheory Filter Set Topology Function
namespace HeightGeometry.Frame
variable {B : Type} [MeasurableSpace B] (ρ : Measure B) [IsFiniteMeasure ρ]
  (c : ℝ) (f : Set B → ℝ) (b : ∀ S, MeasurableSet S → 0 ≤ f S ∧ f S ≤ c * ρ.real S)
  (a : ∀ S T, MeasurableSet S → MeasurableSet T → Disjoint S T → f (S ∪ T) = f S + f T)

include a b

theorem mass_sum {T : ℕ → Set B} (h : ∀ i, MeasurableSet (T i))
    (d : Pairwise (Disjoint on T)) : HasSum (fun n => f (T n)) (f (⋃ i, T i)) := by
  let D (s : Finset ℕ) := ⋃ i ∈ s, T i
  let U := ⋃ i, T i
  have m (s) : MeasurableSet (D s) := MeasurableSet.iUnion fun i =>
    MeasurableSet.iUnion fun _ => h i
  have p (s) : f (D s) = ∑ i ∈ s, f (T i) := by
    induction s using Finset.induction_on with
    | empty =>
      have v := b ∅ MeasurableSet.empty
      simp [D,le_antisymm (by simpa using v.2 : f ∅ ≤ 0) v.1]
    | @insert i s e ih =>
      have r : Disjoint (T i) (D s) := by
        simp only [D,disjoint_iUnion_right]
        exact fun j jmem => d (by rintro rfl; contradiction)
      rw [Finset.sum_insert e,← ih,show D (insert i s) = T i ∪ D s from
        Finset.set_biUnion_insert _ _ _,a _ _ (h i) (m s) r]
  have mono : Monotone D := fun _ _ l => iUnion₂_subset fun i k =>
    subset_iUnion₂_of_subset i (l k) (Subset.refl _)
  have ub (s) : D s ⊆ U := iUnion₂_subset fun i _ => subset_iUnion T i
  have v : (⋃ s, D s) = U := by
    refine Subset.antisymm (iUnion_subset ub) (iUnion_subset fun i => ?_)
    exact subset_iUnion_of_subset {i} (by simp [D])
  have lim := tendsto_measure_iUnion_atTop (μ := ρ) mono
  rw [v] at lim
  have y : Tendsto (fun s => ρ.real (D s)) atTop (𝓝 (ρ.real U)) :=
    (ENNReal.tendsto_toReal (measure_ne_top ρ U)).comp lim
  have bounds (s) : f U - c * (ρ.real U - ρ.real (D s)) ≤ (∑ i ∈ s, f (T i)) ∧
      (∑ i ∈ s, f (T i)) ≤ f U := by
    have e := (MeasurableSet.iUnion h).diff (m s)
    have q := a (D s) (U \ D s) (m s) e disjoint_sdiff_right
    rw [union_sdiff_cancel (ub s)] at q
    obtain ⟨l,r⟩ := b _ e
    rw [measureReal_sdiff (ub s) (m s)] at r
    rw [← p]
    constructor <;> linarith only [l,r,q]
  have e : Tendsto (fun s => f U - c * (ρ.real U - ρ.real (D s))) atTop (𝓝 (f U)) := by
    simpa using (tendsto_const_nhds (x := f U)).sub
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub y) (a := c) (b := ρ.real U - ρ.real U))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le e tendsto_const_nhds
    (fun s => (bounds s).1) (fun s => (bounds s).2)

theorem dominated_mass :
    ∃ μ : Measure B, IsFiniteMeasure μ ∧ ∀ S, MeasurableSet S → μ.real S = f S := by
  have z : f ∅ = 0 := by
    have v := b ∅ MeasurableSet.empty
    exact le_antisymm (by simpa using v.2) v.1
  let g := fun (S : Set B) (_ : MeasurableSet S) => ENNReal.ofReal (f S)
  have a₀ : g ∅ MeasurableSet.empty = 0 := by simp [g,z]
  have u : ∀ ⦃T : ℕ → Set B⦄ (h : ∀ i, MeasurableSet (T i)), Pairwise (Disjoint on T) →
      g (⋃ i, T i) (MeasurableSet.iUnion h) = ∑' i, g (T i) (h i) := by
    intro T h d
    have e := mass_sum ρ c f b a h d
    unfold g
    rw [← e.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun i => (b _ (h i)).1) e.summable]
  refine ⟨Measure.ofMeasurable g a₀ u,⟨?_⟩,fun S s => ?_⟩
  · rw [Measure.ofMeasurable_apply _ MeasurableSet.univ]
    exact ENNReal.ofReal_lt_top
  rw [Measure.real_def,Measure.ofMeasurable_apply _ s]
  exact ENNReal.toReal_ofReal (b S s).1

end HeightGeometry.Frame
