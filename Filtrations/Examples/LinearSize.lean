import Filtrations.Examples.Realization
import Filtrations.Information.BlockFlags

/-!
# Eight outcomes per excluded interval

A visible tag allows a disjoint union in place of the independent product.
All observations use the uniform law on the full sample.
-/

noncomputable section
namespace Filtrations
open Observation

/-- Each interval needs only one tagged block of eight outcomes in this construction. -/
theorem linear_realization (gs : List Gap) (hne : gs ≠ []) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω), Fintype.card Ω = 8 * gs.length ∧
      ∃ A B, (uniformRank Ω).Spectrum A B gs ∧
        (∀ z > 2, A z = ⊥) ∧ (∀ z > 2, B z = ⊥) := by
  induction gs with
  | nil => exact (hne rfl).elim
  | cons g gs ih =>
    obtain ⟨X,Y,hxy,hX,hY⟩ := EightCycle.data.realize_gap_bounded g
    rcases eq_or_ne gs [] with rfl | hn
    · exact ⟨EightCycle.Sample,inferInstance,inferInstance,by norm_num [EightCycle.Sample],
        X,Y,hxy,hX,hY⟩
    obtain ⟨Ω,inst,pos,hcard,A,B,hab,hA,hB⟩ := ih hn
    have hd : (0:ℝ) < 2 := by norm_num
    refine ⟨EightCycle.Sample ⊕ Ω,inferInstance,inferInstance,?_,
      tagged X A hd,tagged Y B hd,?_,tagged_ends _ _ _,tagged_ends _ _ _⟩
    · rw [Fintype.card_sum,hcard,List.length_cons,mul_add,mul_one,add_comm]
      norm_num [EightCycle.Sample]
    intro u hu hu'
    rw [admits_tagged hd hX hY hA hB hu hu', hxy u hu hu',hab u hu hu',
      excluded_cons,excluded_cons,not_or]
    simp [Excluded]

/-- Finite partition flags have exactly the spectra of finite ranked lattices.
The statement quantifies over all intermediate flags in each lattice. -/
theorem classify_spectra (S : Set ℝ) :
    (∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (A B : Flag (Observation Ω)),
      ∀ u : ℝ, 0 < u → u < 1 → (u ∈ S ↔ (uniformRank Ω).Admits A B u)) ↔
    ∃ gs : List Gap, ∀ u : ℝ, 0 < u → u < 1 → (u ∈ S ↔ ¬ Excluded gs u) := by
  constructor
  · rintro ⟨Ω,i,j,A,B,hs⟩
    letI : Fintype (Observation Ω) := @Fintype.ofFinite _ finite
    obtain ⟨gs,hg⟩ := (uniformRank Ω).finite_gaps A B
    exact ⟨gs,fun u hu hu' => (hs u hu hu').trans (hg u hu hu')⟩
  rintro ⟨gs,hg⟩
  obtain ⟨Ω,i,j,_,A,B,hs⟩ := independent_realization gs
  exact ⟨Ω,i,j,A,B,fun u hu hu' => (hg u hu hu').trans (hs u hu hu').symm⟩

end Filtrations
