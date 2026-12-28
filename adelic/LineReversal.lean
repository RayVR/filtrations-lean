import ProjectivePencil

/-!
# Many reversals of one profile

Each line of a two-dimensional space gives one
profile. For any two different lines, a single
frame gives their opposite coefficient vectors.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Discrete Discrete.PartitionProfile
  Gaussian Gaussian.RankFamily ValuedModule RankModule Matrix Module
open scoped NNReal

namespace HeightGeometry.Branch
open Flags
local notation "V" => ((Site →₀ ℝ) × ℝ)
local notation "T" => (Unit ⊕ Unit)

theorem weights_minus {S : Finset Site} (x : S → ℝ) : weights (-x) = -weights x := by
  have h := weights_add (0 : S → ℝ) 0
  rw [zero_add] at h
  have z : weights (0 : S → ℝ) = 0 := by
    apply add_left_cancel (a := weights (0 : S → ℝ))
    rw [add_zero]
    exact h.symm
  exact eq_neg_of_add_eq_zero_left (by rw [← weights_add,neg_add_cancel,z])

theorem line_labels (k : Type) [Field k] [Fintype k] :
    ∃ (u : Option k → Label) (ξ : Site →₀ ℝ),
      siteVariance ξ = 2 * Real.log (Fintype.card k) ∧
      ∀ i j, i ≠ j → ∃ g : LocalPerm,
        frame g (ξ,0) = u i ∧ frame g (-ξ,0) = u j := by
  obtain ⟨b₀,_,_⟩ := basis_lines (show (none : Option k) ≠ some 0 by simp)
  obtain ⟨S,f,⟨e⟩⟩ := choose_block k (Fin 2)
  let α : Pattern S ≃ ((k × k) →ₗ[k] k) :=
    (Equiv.piCongrRight e).trans ((b₀.reindex f).constr k).toEquiv
  refine ⟨fun i => (Flags.profile e α (reindex f (lineFlag i)),0),
    weights (contrast ∘ f.symm),?_,?_⟩
  · rw [weights_var (symbol_card e)]
    simp only [Function.comp_apply]
    rw [f.symm.sum_comp (fun i => contrast i ^ 2)]
    norm_num [Fin.sum_univ_two,contrast]
  intro i j ne
  obtain ⟨b,l,r⟩ := contrasts ne
  refine ⟨changeBasis e α (b.reindex f),?_,?_⟩
  · dsimp only
    rw [l,reindex_flag,profile_flag]
    rfl
  dsimp only
  rw [r,reindex_flag,profile_flag,← weights_minus]
  rfl

end HeightGeometry.Branch
