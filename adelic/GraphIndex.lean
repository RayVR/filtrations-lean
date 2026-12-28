import GraphSum

/-!
# The determinant at a finite level

For a difference with nonzero determinant, every level
divisible by its absolute determinant realizes the index.
The elementary divisor theorem would permit smaller levels.
-/

noncomputable section
open Function Module
namespace HeightGeometry.Graphs
open Observations
variable {Λ : Type} [AddCommGroup Λ]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ Λ)
  (A B : Λ →ₗ[ℤ] Λ)

include b

theorem range_index (h : LinearMap.det A ≠ 0) :
    A.range.toAddSubgroup.index = (LinearMap.det A).natAbs := by
  classical
  have inj : Injective A := by
    have nz : (LinearMap.toMatrix b b A).det ≠ 0 := by rw [LinearMap.det_toMatrix]; exact h
    intro x y eq
    apply b.repr.injective
    apply DFunLike.coe_injective
    apply Matrix.mulVec_injective_of_det_ne_zero nz
    rw [LinearMap.toMatrix_mulVec_repr,LinearMap.toMatrix_mulVec_repr,eq]
  let c := b.map (LinearEquiv.ofInjective A inj)
  have eq : b.det (fun i => ((c i : A.range) : Λ)) = LinearMap.det A := by
    change b.det (A ∘ b) = _
    rw [Basis.det_comp,Basis.det_self,mul_one]
  exact (AddSubgroup.index_eq_natAbs_det b A.range.toAddSubgroup c).trans (congrArg _ eq)

theorem determinant {n : ℕ} (h : LinearMap.det (B-A) ≠ 0)
    (dvd : (LinearMap.det (B-A)).natAbs ∣ n) :
    (atLevel A n ⊔ atLevel B n).index = (LinearMap.det (B-A)).natAbs := by
  rw [level_sum]
  have le : multiples Λ n ≤ (B-A).range.toAddSubgroup :=
    index_kills (by rwa [range_index b (B-A) h])
  rw [sup_eq_left.mpr le,range_index b (B-A) h]

end HeightGeometry.Graphs
