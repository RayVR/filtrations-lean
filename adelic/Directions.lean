import FixedLines

/-!
# A transcendence basis with the same fixed local contacts

At any divergent height scale, a single class of rational germs
contains both a constant and a transcendence basis. At least
continuum many independent motions occur inside that class.
-/

noncomputable section

open NumberField IsDedekindDomain ValuedModule RankModule Matrix PlaceModule MetricLattice
  Filter Topology Discrete Finset
open scoped House

namespace ArithmeticLine

variable {K : Type} [Field K] [NumberField K] {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : AdelicModel K)

open Hyperrat
open scoped Cardinal

variable {I : Type} {U : Ultrafilter I} {L : U.Scale}

/-- A set that generates the field contains a transcendence basis
over the field of small height. -/
private theorem extract_basis {S : Set (Hyperrat L)} (gen : Subfield.closure S = ⊤) :
    ∃ T ⊆ S, IsTranscendenceBasis (smallHeightField L) (fun u : T => u.1) := by
  have field : IntermediateField.adjoin (smallHeightField L) S = ⊤ := by
    apply IntermediateField.toSubfield_injective
    rw [IntermediateField.adjoin_toSubfield]
    exact top_unique (gen.symm.trans_le (Subfield.closure_mono Set.subset_union_right))
  have alg : Algebra.IsAlgebraic (IntermediateField.adjoin (smallHeightField L) S)
      (Hyperrat L) := by
    exact ⟨fun a => IsAlgebraic.of_mem (show a ∈ IntermediateField.adjoin (smallHeightField L) S
      from by rw [field]; exact IntermediateField.mem_top)⟩
  let _ := IntermediateField.isAlgebraic_adjoin_iff_top.mp alg
  exact exists_isTranscendenceBasis_subset S

/-- All fixed local probes agree on a reference germ and an entire
transcendence basis. The values on the basis specify one derivation
uniquely. All choices of those values occur. -/
theorem independent_motions (L : U.Scale) :
    ∃ t ∈ smallHeightField L, t ∈ sameLimits L ∧
      (∀ᶠ i in U, term t i ≠ 0 ∧ term t i ≠ 1) ∧
      ∃ T ⊆ sameContacts A t, Cardinal.continuum ≤ Cardinal.mk T ∧
        IsTranscendenceBasis (smallHeightField L) (fun u : T => u.1) ∧
        ∀ y : T → Hyperrat L, ∃! D : Derivation (smallHeightField L) (Hyperrat L) (Hyperrat L),
          ∀ u : T, D u.1 = y u := by
  obtain ⟨t,small,limits,avoid,gen⟩ := generate_fixed A L
  obtain ⟨T,sub,basis⟩ := extract_basis gen
  refine ⟨t,small,limits,avoid,T,sub,basis.cardinalMk_eq_trdeg.symm ▸ continuum_le L,basis,?_⟩
  intro y
  obtain ⟨D,values⟩ := Derivation.exists_apply_eq_of_algebraicIndependent
    basis.1 y
  exact ⟨D,values,fun _ h => FunctionField.derivation_ext basis fun u =>
    (h u).trans (values u).symm⟩

end ArithmeticLine
