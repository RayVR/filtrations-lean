import ResidueLattice
import UniformTower

/-!
# All finite quotients of one lattice on a common sample space

Each subgroup of finite index defines one fixed observation.
For a pair of subgroups, a single frame realizes both
observations and also their sum and intersection.
-/

noncomputable section
open Discrete Discrete.PartitionProfile Function Set Filter
  RankModule RealFiltration CatZeroCone MetricLattice
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Observations
variable {Λ : Type} [AddCommGroup Λ]
  {H J N : AddSubgroup Λ} {u : SampleSpace → Λ}
open Module
variable {ι : Type} [Fintype ι] (b : Basis ι ℤ Λ)

/-- Four blocks of one frame represent the reversed lattice
operations on finite quotients. -/
def Compatible (p : AddSubgroup Λ → PartitionProfile) : Prop :=
  (∀ H : AddSubgroup Λ, H.FiniteIndex → ∃ u : SampleSpace → Λ, ∃ h : Uniform (residue H u), p H = observe h) ∧
  ∀ H J : AddSubgroup Λ, H.FiniteIndex → J.FiniteIndex →
    ∃ (g : LocalPerm) (I T : Finset Site),
      p H = g • block 1 I ∧ p J = g • block 1 T ∧
      p (H ⊔ J) = g • block 1 (I ∩ T) ∧ p (H ⊓ J) = g • block 1 (I ∪ T)

include b in
theorem table : ∃ p : AddSubgroup Λ → PartitionProfile, Compatible p := by
  classical
  obtain ⟨s,unif,agree⟩ := tower (depth Λ) depth_anti (depth_finite b)
  have at_index (H : AddSubgroup Λ) [H.FiniteIndex] :
      Uniform (residue H (s H.index)) := residue_mono (cofinal H) (unif _)
  let p := fun H : AddSubgroup Λ =>
    if _h : H.FiniteIndex then observe (at_index H) else 0
  have fixed (H : AddSubgroup Λ) [H.FiniteIndex] :
      p H = observe (at_index H) := dite_eq_left ‹H.FiniteIndex›
  have read (H : AddSubgroup Λ) [H.FiniteIndex] (n : ℕ) (hn : H.index ≤ n)
      {g : LocalPerm} {I : Finset Site}
      (k : Setoid.ker (residue H (s n)) = Setoid.ker (g • pattern I)) :
      p H = g • block 1 I := by
    rw [fixed]
    apply observe_block
    rwa [agree_at (cofinal H) (agree _ _ hn)] at k
  refine ⟨p,fun H h => ⟨_,at_index H,fixed H⟩,?_⟩
  intro H J hH hJ
  have _ : (H ⊔ J).FiniteIndex := AddSubgroup.finiteIndex_of_le (H := H) le_sup_left
  let n := H.index + J.index + (H ⊔ J).index + (H ⊓ J).index
  have d : depth Λ n ≤ H ⊓ J := (depth_anti (show (H ⊓ J).index ≤ n by unfold n; omega)).trans
    (cofinal _)
  obtain ⟨g,I,T,l,r,c,w⟩ := quotient_frame (residue_mono d (unif n))
  exact ⟨g,I,T,read H n (by unfold n; omega) l,read J n (by unfold n; omega) r,
    read _ n (by unfold n; omega) c,read _ n (by unfold n; omega) w⟩

end HeightGeometry.Observations
