import CoordinateDimension

/-!
# Two changes of height on the same adelic model

Both prices are additive, invariant under local permutations
and monotone on kernels. The rank, the Gaussian data and
the lattices at every prime remain fixed. The two new heights
agree on every product of coordinate subspaces.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix Filter
  Topology Discrete GaussianModel AdelicModel
open Tensor (mass mass_nonneg)
open scoped House

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ]
  {A : AdelicModel F} {S : A.M.Sub ι} {l : ι → ℝ}
open scoped NNReal

/-- Add c times the dimension to each raw height. -/
def dimensionHeight (A : AdelicModel F) (c : ℝ≥0) : AdelicModel F :=
  { A with
    η := fun U => A.η U + c * dim U.sub
    η_add := by
      intro U V
      change A.η (U.directSum V) + c * dim (U.sub.directSum V.sub) = _
      rw [A.η_add,dimension_sum,mul_add,add_add_add_comm]
    η_infKer_add_le := by
      intro U κ _ p s n
      have h : (U.infKer p).sub ≤ U.sub := fun _ hx => (Sub.mem_infKer.mp hx).1
      have le := mul_le_mul_of_nonneg_left (dim_mono h) c.coe_nonneg
      linarith only [A.η_infKer_add_le U p s n,le]
    η_smul := by
      intro g U
      have h : dim (g • U).sub = dim U.sub := (A.action (.ofLocalPerm g)).dim_app _
      rw [A.η_smul,h] }

/-- Add c times the sum of dimensions of coordinate images. -/
def projectionHeight (A : AdelicModel F) (c : ℝ≥0) : AdelicModel F :=
  { A with
    η := fun U => A.η U + c * coordinateDimension U.sub
    η_add := by
      intro U V
      change A.η (U.directSum V) + c * coordinateDimension (U.sub.directSum V.sub) = _
      rw [A.η_add,coordinate_dimension_sum,mul_add,add_add_add_comm]
    η_infKer_add_le := by
      intro U κ _ p s n
      have h : (U.infKer p).sub ≤ U.sub := fun _ hx => (Sub.mem_infKer.mp hx).1
      have le := mul_le_mul_of_nonneg_left (coordinate_compare (U.infKer p).sub U.sub
        (fun _ _ x hx => ⟨x,h hx,fun _ _ => rfl⟩)) c.coe_nonneg
      linarith only [A.η_infKer_add_le U p s n,le]
    η_smul := by
      intro g U
      rw [A.η_smul,coordinate_action] }

theorem same_box_height (A : AdelicModel F) (c : ℝ≥0)
    (U : ι → A.M.Sub Unit) (h : IsDefinableFrom A.steps (Sub.box U)) :
    (dimensionHeight A c).η ⟨Sub.box U,h⟩ = (projectionHeight A c).η ⟨Sub.box U,h⟩ :=
  congrArg (fun r : ℝ => A.η ⟨Sub.box U,h⟩ + c*r) (coordinate_box U).symm

theorem same_step_height (A : AdelicModel F) (c : ℝ≥0)
    (U : A.M.Sub Unit) (h : IsDefinableFrom A.steps U) :
    (dimensionHeight A c).η ⟨U,h⟩ = (projectionHeight A c).η ⟨U,h⟩ := by
  have eq : Sub.box (fun _ : Unit => U) = U := by
    refine Sub.ext fun _ => ?_
    rw [Sub.mem_box,Sub.mem_iff_toSubmodule]
    exact ⟨fun u => u (),fun u i => by cases i; exact u⟩
  have proof : coordinateDimension U = dim U := by
    simpa only [eq] using coordinate_box (fun _ : Unit => U)
  exact congrArg (fun r : ℝ => A.η ⟨U,h⟩ + c*r) proof.symm

end JetGeometry
