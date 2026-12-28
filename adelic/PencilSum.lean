import PencilIndex

/-!
# Local cost of addition on two members of a pencil

The images of the integral rows lie in the full reductions
of their outputs. Thus the loss on the sum of the row images
also bounds the index of addition on the outputs.
-/

noncomputable section
open RankModule ValuedModule RealFiltration Matrix
  PlaceModule PlaceModule.IntegralStructure MetricLattice CompleteMetricLattice
  CatZeroCone FiltrationPairing Filter Topology
open scoped RealInnerProductSpace NNReal
namespace JetGeometry

variable {O F R : Type} [CommRing O] [Field F] [Algebra O F] [CommRing R] [Algebra O R]
  {M : RankModule F} {P : PlaceModule R} (L : P.IntegralStructure O M)
  {ι : Type} [Fintype ι]
variable {A C D : M.Sub Unit} (h : IsCompl A D) (g : IsCompl A C)
  {p q u s : O}
local notation "B" => (pencilSource A C D)
local notation "Z" => (splitRelation A C D)
local notation "Hor" => (A ⊓ (C ⊔ D))
local notation "I" => (C ⊓ D)
local notation "ιf" => (algebraMap O F)
local notation "Y(" a "," b ")" => (pencilSpace A C D (ιf a) (ιf b))
local notation "Id" => (1 : Matrix Unit Unit O)
local notation "plus" => (Matrix.fromCols Id Id)

variable (projFin : L.HasFiniteIndex (secondRow O) (pencilSource A C D))
  (outFin : L.HasFiniteIndex (sumRow O) (splitRelation A C D))

include h g projFin outFin in
theorem pencil_joint_index (left : IsCoprime p q) (right : IsCoprime u s)
    (det : ιf (p*s-q*u) ≠ 0)
    (scale : L.HasFiniteIndex ((p*s-q*u) • Id) Hor) :
    let W := Sub.directSum Y(p,q) Y(u,s)
    L.HasFiniteIndex plus W ∧ L.index plus W ≤
      2 * L.index (secondRow O) B + L.index (sumRow O) Z +
        L.index ((p*s-q*u) • Id) Hor := by
  intro W
  have det' : ιf p * ιf s - ιf q * ιf u ≠ 0 := by simpa using det
  have img : W.map ((plus).mapAlgebraMap F) = C ⊔ D := by
    simp [W,fromCols_map,add_row_image,(pencil_distinct h g (left.map ιf) (right.map ιf) det').1]
  have scaled : (Hor).map (((p*s-q*u) • Id).mapAlgebraMap F) = Hor := by
    have eq : ((p*s-q*u) • Id).mapAlgebraMap F = ιf (p*s-q*u) • (1 : Matrix Unit Unit F) := by
      ext
      simp
    rw [eq,Sub.map_smul_of_isUnit (isUnit_iff_ne_zero.mpr det),Sub.map_one]
  apply row_index_le
  intro n
  apply le_trans _ (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (le_ciSup projFin (n:ℕ)) (by norm_num : (0:ℝ) ≤ 2))
    (le_ciSup outFin (n:ℕ))) (le_ciSup scale (n:ℕ)))
  rw [row_index_eq,pencil_projection_index,pencil_sum_index L h g,row_index_eq,img,scaled,
    mul_left_comm (2:ℝ),← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let π := L.reduction n
  have r : π.app B = (π.app I).directSum (π.app (splitLift A D C)) :=
    π.isLax.map_directSum _ _
  have i (a b : O) := pencil_reduction_inside (A := A) (C := C) (D := D) L a b n
  have proj : (π.app B).map (secondRow O) ≤ π.app Hor := by
    have le : (π.app B).map (secondRow O) ≤ π.app ((B).map ((secondRow O).mapAlgebraMap F)) :=
      π.map_app_le _ _
    rwa [show (secondRow O).mapAlgebraMap F = secondRow F by simp [secondRow,fromCols_map],
      pencil_projection] at le
  rw [r] at i proj
  have d := pencil_double_defect right proj (i p q) (i u s)
  rw [← r,π.dim_app,π.dim_app,π.dim_app] at d
  have output (a b : O) : (π.app B).map (pencilRow a b) ≤ π.app Y(a,b) := by
    have le : (π.app B).map (pencilRow a b) ≤ π.app ((B).map ((pencilRow a b).mapAlgebraMap F)) :=
      π.map_app_le _ _
    rw [pencilRow_algebra] at le
    exact le
  have all : (π.app B).map (pencilRow p q) ⊔ (π.app B).map (pencilRow u s) ≤
      (π.app W).map plus := by
    unfold W
    rw [π.isLax.map_directSum,add_row_image]
    exact sup_le_sup (output p q) (output u s)
  rw [← (pencil_dimensions h g).2,← (pencil_dimensions h g).1]
  exact le_trans (sub_le_sub_left (dim_mono all) _) d

end JetGeometry
