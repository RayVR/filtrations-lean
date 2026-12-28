import Filtrations.Examples.EightCycle
import Filtrations.Information.Product

/-!
# Classification of interpolation spectra

Every finite union of open intervals in the unit interval occurs as
the set of excluded fractions for two flags of finite partitions.
The endpoints of the intervals need not be rational.
-/

noncomputable section
namespace Filtrations
open Observation

theorem excluded_cons (g : Gap) (gs : List Gap) (u : ℝ) :
    Excluded (g :: gs) u ↔ g.covers u ∨ Excluded gs u := by
  simp [Excluded, or_and_right,exists_or]

/-- An independent source with three fair bits for each interval suffices.
The intermediate observation may be any partition of the product sample. -/
theorem independent_realization (gs : List Gap) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω), Fintype.card Ω = 8 ^ gs.length ∧
      ∃ A B, (uniformRank Ω).Spectrum A B gs := by
  induction gs with
  | nil =>
    let h := uniformRank Unit
    let A := Flag.single (⊥ : Observation Unit)
    refine ⟨Unit,inferInstance,inferInstance,by simp,A,A,fun u _ _ => ?_⟩
    have hz : h.distance A A = 0 := by
      have ht := h.distance_sq A A
      unfold Rank.square at ht
      exact sq_eq_zero_iff.mp (by linarith)
    exact ⟨fun _ => by simp [Excluded],fun _ => ⟨A, by change h.Between A A A u (1-u)
                                                       simp [Rank.Between,hz]⟩⟩
  | cons g gs ih =>
    obtain ⟨Ω,inst,hn,hcard,A,B,hab⟩ := ih
    obtain ⟨X,Y,hxy⟩ := EightCycle.any_gap g
    refine ⟨EightCycle.Sample × Ω,inferInstance,inferInstance,?_,product X A,product Y B,
      fun u hu hu' => ?_⟩
    · rw [Fintype.card_prod,hcard,List.length_cons,pow_succ,mul_comm]
      norm_num [EightCycle.Sample]
    rw [admits_product _ _ _ _ hu hu', hxy _ hu hu',hab _ hu hu',excluded_cons,
      excluded_cons,not_or]
    simp [Excluded]

/-- An arbitrary pair on any finite ranked lattice has the same admissible
fractions as some pair of partition flags on a uniform probability space. -/
theorem uniform_simulation {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    (h : Rank L) (A B : Flag L) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (X Y : Flag (Observation Ω)),
      ∀ u : ℝ, 0 < u → u < 1 → (h.Admits A B u ↔ (uniformRank Ω).Admits X Y u) := by
  obtain ⟨gs,hgs⟩ := h.finite_gaps A B
  obtain ⟨Ω,i,j,_,X,Y,hxy⟩ := independent_realization gs
  exact ⟨Ω,i,j,X,Y,fun u hu hu' => (hgs u hu hu').trans (hxy u hu hu').symm⟩

end Filtrations
