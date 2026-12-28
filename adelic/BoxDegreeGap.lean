import HeightVariation
import MarkedEqualities

/-!
# The marked geometry does not determine the arithmetic box degree

The two models have the same lattices, the same raw heights
on all products of subspaces and the same marked data. The
difference of their box degrees can be prescribed on the
whole space. The statement is at the original scale.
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
open ParabolicBundle CatZeroCone

theorem projection_box_degree (A : AdelicModel F) (c : ℝ≥0) {S : A.M.Sub ι}
    (hs : IsDefinableFrom A.steps S) (l : ι → ℝ) :
    (projectionHeight A c).boxDeg l S = A.boxDeg l S := by
  let B := projectionHeight A c
  let D := {P : A.Presentation S // P.FitsIn l}
  let E := {P : B.Presentation S // P.FitsIn l}
  let e : D ≃ E :=
    ⟨fun p => ⟨⟨p.val.A,p.val.p,p.val.q,p.val.map_eq⟩,p.property⟩,
      fun p => ⟨⟨p.val.A,p.val.p,p.val.q,p.val.map_eq⟩,p.property⟩,fun _ => rfl,fun _ => rfl⟩
  have eq := projection_cost A hs l 1 0
    (fun U => c * coordinateDimension U)
    (fun U V h _ => mul_le_mul_of_nonneg_left (coordinate_compare U V h) c.coe_nonneg)
  refine (e.iSup_comp (g := fun p : E => p.val.deg)).symm.trans (Eq.trans ?_ eq)
  apply congrArg iSup
  funext p
  change A.η p.val.kernel + c * coordinateDimension p.val.kernel.sub + p.val.index -
    (A.η p.val.A + c * coordinateDimension p.val.A.sub) - Real.log p.val.q * dim S = _
  rw [Presentation.deg]
  ring

theorem dimension_box_degree (A : AdelicModel F) (c : ℝ≥0) {S : A.M.Sub ι}
    (hs : IsDefinableFrom A.steps S) (l : ι → ℝ) :
    (dimensionHeight A c).boxDeg l S = A.boxDeg l S - c * dim S := by
  let B := dimensionHeight A c
  let D := {P : A.Presentation S // P.FitsIn l}
  let E := {P : B.Presentation S // P.FitsIn l}
  let e : D ≃ E :=
    ⟨fun p => ⟨⟨p.val.A,p.val.p,p.val.q,p.val.map_eq⟩,p.property⟩,
      fun p => ⟨⟨p.val.A,p.val.p,p.val.q,p.val.map_eq⟩,p.property⟩,fun _ => rfl,fun _ => rfl⟩
  have : Nonempty D := nonempty_fitsIn (𝒜 := A) hs l
  have upper : BddAbove (Set.range (fun p : D => p.val.deg)) :=
    ⟨_,Set.forall_mem_range.mpr (fun p => p.property.le_boxDeg)⟩
  refine (e.iSup_comp (g := fun p : E => p.val.deg)).symm.trans
    (Eq.trans ?_ (ciSup_sub upper _).symm)
  apply congrArg iSup
  funext p
  change A.η p.val.kernel + c * dim p.val.kernel.sub + p.val.index -
    (A.η p.val.A + c * dim p.val.A.sub) - Real.log p.val.q * dim S = _
  have rank := dim_map_add_dim_infKer (p.val.p.mapAlgebraMap F) p.val.A.sub
  rw [p.val.map_eq] at rank
  change dim S + dim p.val.kernel.sub = dim p.val.A.sub at rank
  rw [Presentation.deg]
  linear_combination (c:ℝ) * rank

private theorem height_at_top (A : AdelicModel F) :
    A.height (RealFiltration.indicator (⊤ : A.M.Sub Unit)) = -A.boxDeg 0 (⊤ : A.M.Sub Unit) := by
  rw [height,RealFiltration.lovasz_indicator,boxDeg_bot,sub_zero]

/-- At rank one the gap in the two heights of the indicator
is exactly the chosen amount. -/
theorem indicator_height_gap (A : AdelicModel F) (c : ℝ≥0) :
    let z := RealFiltration.indicator (⊤ : A.M.Sub Unit)
    (dimensionHeight A c).height z = (projectionHeight A c).height z + c := by
  intro z
  refine (height_at_top (dimensionHeight A c)).trans (Eq.trans ?_
    (congrArg (· + (c:ℝ)) (height_at_top (projectionHeight A c))).symm)
  change -(dimensionHeight A c).boxDeg 0 (⊤ : A.M.Sub Unit) =
    -(projectionHeight A c).boxDeg 0 (⊤ : A.M.Sub Unit) + ↑c
  erw [dimension_box_degree A c .top,projection_box_degree A c .top,dim_top]
  simp only [Fintype.card_unit,Nat.cast_one]
  ring

/-- The entire marked filtration is identical for the two
models, including its value at every point. -/
theorem unchanged_marks (A : AdelicModel F) (c : ℝ≥0) (ν : ι ↪ OnePoint F)
    (z : ι → Ultrapower A.M.Filtration) :
    let X : FiltrationCone F := ⟨dimensionHeight A c⟩
    let Y : FiltrationCone F := ⟨projectionHeight A c⟩
    hnFiltration (X := (X : Type 1)) ν z = hnFiltration (X := (Y : Type 1)) ν z := by
  rfl

end JetGeometry
