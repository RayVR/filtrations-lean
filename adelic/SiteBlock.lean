import New.Model.Gaussian.Profile.Basic
import Mathlib

/-!
# Changes of coordinates on a finite block

A block of sites of size q is a set of independent
symbols. Identify its outcomes with the linear forms on
a vector space over a field of order q. Each choice of
basis now gives a permutation of the block.
-/

noncomputable section
open scoped NNReal
open Set Module Discrete Discrete.PartitionProfile

namespace HeightGeometry.Flags
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]
  {S : Finset Site}

/-- Zero extension outside the block. -/
def weights (x : S → ℝ) : Site →₀ ℝ := Finsupp.indicator S fun i h => x ⟨i,h⟩

theorem weights_in (x : S → ℝ) (i : S) : weights x i = x i :=
  Finsupp.indicator_of_mem i.2 _

theorem weights_out (x : S → ℝ) (i : Site) (hi : i ∉ S) : weights x i = 0 := by
  simp [weights,Finsupp.indicator_apply,hi]

theorem weights_sub (x y : S → ℝ) : weights (x-y) = weights x - weights y := by
  ext i
  by_cases hi : i ∈ S <;> simp [weights,Finsupp.indicator_apply,hi]

theorem weights_add (x y : S → ℝ) : weights (x+y) = weights x + weights y := by
  ext i
  by_cases hi : i ∈ S <;> simp [weights,Finsupp.indicator_apply,hi]

theorem weights_smul (c : ℝ≥0) (x : S → ℝ) : weights (c • x) = c • weights x := by
  ext i
  by_cases hi : i ∈ S <;> simp [weights,Finsupp.indicator_apply,hi]

theorem weights_var {q : ℕ} (size : ∀ i : S, (i.val.1:ℕ) = q) (x : S → ℝ) :
    siteVariance (weights x) = (∑ i : S, x i ^ 2) * Real.log q := by
  classical
  change ∑ i ∈ (weights x).support, weights x i ^ 2 * Real.log (i.1:ℕ) = _
  have sub : (weights x).support ⊆ S := Finsupp.support_indicator_subset S _
  rw [Finset.sum_subset sub (by
    intro i _ h
    rw [Finsupp.notMem_support_iff.mp h]
    simp),← Finset.sum_attach, Finset.sum_mul]
  change ∑ i : S, weights x i.val ^ 2 * Real.log (i.val.1:ℕ) = _
  exact Finset.sum_congr rfl fun i _ => by rw [weights_in,size]

variable (e : ∀ i : S, Discrete.Symbol i.val ≃ k)
  (α : Pattern S ≃ (V →ₗ[k] k)) (b : Basis S k V)

/-- The pattern of values of a linear form on this basis. -/
def coordinates : Equiv.Perm (Pattern S) :=
  (α.trans (b.constr k).symm.toEquiv).trans (Equiv.piCongrRight e).symm

theorem coordinates_eval (p : Pattern S) (i : S) :
    e i (coordinates e α b p i) = α p (b i) := by
  let z : S → k := (b.constr k).symm (α p)
  change Equiv.piCongrRight e ((Equiv.piCongrRight e).symm z) i = _
  rw [Equiv.apply_symm_apply]
  exact (b.constr_basis k z i).symm.trans (by simp [z])

def changeBasis : LocalPerm :=
  (⟨extendPerm S (coordinates e α b),
    mem_localPerms (apply_eq_of_mem_localPermsOn ⟨_,rfl⟩)
      (fun n hn => ⟨S,fun _ _ agree => by
        simp [extendPerm_apply,Function.updateFinset,hn,agree]⟩)⟩ : LocalPerm)⁻¹

theorem pattern_basis (ω : SampleSpace) (i : S) :
    e i (pattern S (((changeBasis e α b)⁻¹).val ω) i) =
      α (pattern S ω) (b i) := by
  unfold changeBasis
  rw [inv_inv]
  change e i (pattern S (extendPerm S (coordinates e α b) ω) i) = _
  rw [pattern_extendPerm,coordinates_eval]

theorem basis_out (ω : SampleSpace) (i : Site) (hi : i ∉ S) :
    ((changeBasis e α b)⁻¹).val ω i = ω i := by
  unfold changeBasis
  rw [inv_inv]
  exact apply_eq_of_mem_localPermsOn ⟨coordinates e α b,rfl⟩ ω i hi

end HeightGeometry.Flags
