import RelationExtension
import New.Model.Gaussian.Main

/-!
# Joint bounds on slopes of Gaussian ranks

One test uses one integral matrix, one set of primes, and a
list of observables. Each observable may occur several times
with different rotations. The lower bounds have to hold at
arbitrarily small scales for one global rank per test.
-/

noncomputable section
open Filter NumberField IsDedekindDomain Discrete ValuedModule Tensor Gaussian
  Gaussian.GaussianRank Gaussian.RankFamily Real Finset
open scoped House

namespace HeightGeometry.Slopes

open Means
variable {K : Type} [Field K] [NumberField K]
local notation "R" => RankFamily K
local notation "L" => smallScaleFilter K
local notation "M" => ((RankFamily K → ℝ) →ₗ[ℝ] ℝ)

/-- The discrepancy of one surjective matrix from its Hadamard bound. -/
inductive Block (K : Type) [Field K] [NumberField K] : (RankFamily K → ℝ) → Prop
  | ofMatrix {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ (𝓞 K))
      (hv : v.mulVec.Surjective) (p P) : Block K (slack P v p)

theorem block_zero : Block K 0 := by
  convert Block.ofMatrix (0 : Matrix Empty Empty (𝓞 K))
    (Function.surjective_to_subsingleton _) 0 ∅ using 1
  ext i
  simp [slack,weightedLoss]

theorem block_add : ∀ f g, Block K f → Block K g → ∃ b, Block K b ∧ b ≤ f + g := by
  classical
  rintro _ _ ⟨v,hv,p,P⟩ ⟨w,hw,q,Q⟩
  exact ⟨_,.ofMatrix _ (Matrix.mulVec_surjective_fromBlocks_zero₂₁ hv hw) _ _,
    slack_fromBlocks_le p q⟩

theorem block_comp (a) : ∀ f, Block K f → Block K (f ∘ rotate a) := by
  rintro _ ⟨v,hv,p,P⟩
  rw [slack_comp_rotate]
  exact .ofMatrix _ hv _ _

theorem block_bounded : ∀ f, Block K f → (L).BoundedAtFilter f := by
  rintro _ ⟨v,hv,p,P⟩
  exact (const_boundedAtFilter ..).sub (boundedAtFilter_weightedLoss p hv)

/-- All the requirements in the public construction of the log volumes. -/
abbrev Admissible (ν : M) : Prop := Allowed L rotate (Block K) ν

theorem admissible_iff (ν : M) : Admissible ν ↔ (L).IsGeneralizedLimit ν ∧
    Invariant L rotate ν ∧
    ∀ P ⦃ρ κ : Type⦄ [Fintype ρ] [Fintype κ] ⦃v : Matrix ρ κ (𝓞 K)⦄, v.mulVec.Surjective → ∀ p,
      ν (weightedLoss P v p) ≤ ∑ j, log (mass (v j)) := by
  constructor
  · rintro ⟨hm,hi,h⟩
    refine ⟨hm,hi,fun P _ _ _ _ v hv p => ?_⟩
    have hh := h _ (.ofMatrix v hv p P)
    rwa [slack,map_sub,hm.map_const,sub_nonneg] at hh
  rintro ⟨hm,hi,hh⟩
  refine ⟨hm,hi,?_⟩
  rintro _ ⟨v,hv,p,P⟩
  rw [slack,map_sub,hm.map_const,sub_nonneg]
  exact hh P hv p

theorem exists_admissible (K : Type) [Field K] [NumberField K] :
    ∃ ν : (RankFamily K → ℝ) →ₗ[ℝ] ℝ, Admissible ν := by
  obtain ⟨ν,h⟩ := exists_isGeneralizedLimit_weightedLoss_le K
  exact ⟨ν,(admissible_iff _).mpr h⟩

theorem simultaneous {J : Type*} (u : J → R → ℝ) (bounded : ∀ j, (L).BoundedAtFilter (u j))
    {ε : ℝ} (pos : 0 < ε) :
    (∃ ν : M, Admissible ν ∧ ∀ j, 0 ≤ ν (u j)) ↔
    ∀ b, Block K b → ∀ d : List (J × List UnitPair),
      ∃ᶠ i in L, -ε ≤ b i + sample rotate u d i :=
  test_iff rotate_comm tendsto_rotate block_zero block_add block_comp block_bounded bounded pos

end HeightGeometry.Slopes
