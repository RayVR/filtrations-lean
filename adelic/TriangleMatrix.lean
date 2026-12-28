import RowWidth

/-!
# A binary triangle implements twice a matrix

On input (u,v,x,y) return (p u + p v + y, u + x, v + x).
Give u, v and x the same input space. The last two outputs
range freely over two copies of that space. In their kernel
one has u = v = −x, so the first output ranges over 2 p X + Y.
-/

noncomputable section
open ValuedModule RankModule Matrix MetricLattice
namespace HeightGeometry.Tower

variable {O I J : Type} [CommRing O] {M : RankModule O}
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  (p : Matrix I J O)
local notation "E" => (1 : Matrix J J O)
local notation "D" => (Matrix.fromRows E E)
local notation "P" => (Matrix.fromCols p p)
local notation "B" => (1 : Matrix (J ⊕ J) (J ⊕ J) O)
local notation "T" => (Matrix.fromCols B D)
local notation "G" => (Matrix.fromCols P (0 : Matrix I J O))

def triangle : Matrix (I ⊕ (J ⊕ J)) (((J ⊕ J) ⊕ J) ⊕ I) O :=
  (Matrix.fromCols G 1).fromRows (Matrix.fromCols T 0)

omit [Fintype I] [Fintype J] in
theorem triangle_width (h : RowWidth {1} 1 p) :
    RowWidth {1} 3 (triangle p) := by
  have unit {K : Type} [DecidableEq K] : RowWidth ({1} : Set O) 1 (1 : Matrix K K O) :=
    RowWidth.one (Set.mem_singleton _)
  exact (((h.cols h).cols (RowWidth.zero (m := 0))).cols unit).rows
    (((unit.cols (unit.rows unit)).cols (RowWidth.zero (m := 0))).mono (by decide))

omit [Fintype I] [Fintype J] in
theorem triangle_base {R : Type} [CommRing R] [Algebra O R] :
    (triangle p).mapAlgebraMap R = triangle (p.mapAlgebraMap R) := by
  unfold triangle Matrix.mapAlgebraMap
  simp only [fromRows_map,fromCols_map]
  simp

theorem triangle_onto : Function.Surjective (triangle p).mulVec := by
  intro z
  let x := z ∘ Sum.inr
  let y := z ∘ Sum.inl - P *ᵥ x
  refine ⟨Sum.elim (Sum.elim x (0 : J → O)) y,?_⟩
  rw [triangle,fromRows_mulVec]
  conv_lhs =>
    arg 2
    rw [fromCols_mulVec,fromCols_mulVec,one_mulVec,zero_mulVec,add_zero]
  rw [fromCols_mulVec,fromCols_mulVec,one_mulVec,zero_mulVec,add_zero]
  change ((P *ᵥ x + y) ⊕ᵥ (x + D *ᵥ (0 : J → O))) = z
  rw [mulVec_zero,add_zero,show P *ᵥ x + y = z ∘ Sum.inl by unfold y; abel]
  ext i
  cases i <;> rfl

theorem triangle_rank (U : M.Sub J) (V : M.Sub I) :
    dim ((((U.directSum U).directSum U).directSum V).map (triangle p)) =
      dim (U.directSum U) + dim ((U.directSum V).map (((2:O) • p).fromCols 1)) := by
  have h : U.map D ≤ U.directSum U := by
    rw [Sub.map_le_iff_mem_hom,Sub.mem_hom]
    intro x hx
    rw [onTuples_fromRows,onTuples_one,Sub.mem_directSum]
    exact ⟨hx,hx⟩
  have e := Sub.map_infKer_directSum (U.directSum U) B B U D
  rw [one_mul,Sub.map_one,Sub.infComap_one,inf_eq_right.mpr h] at e
  have a : G = P * (Matrix.fromCols B (0 : Matrix (J ⊕ J) J O)) := by
    rw [Matrix.mul_fromCols,Matrix.mul_one,Matrix.mul_zero]
  have b : P * D = (2:O) • p := by
    rw [fromCols_mul_fromRows,Matrix.mul_one,show (2:O) = 1+1 by norm_num,add_smul,one_smul]
  rw [triangle,vertical_rank,map_sum,map_sum,Sub.map_one,Sub.map_zero,
    sup_bot_eq,sup_eq_left.mpr h,kernel_with_zero,map_sum,a,← Sub.map_map,e,
    Sub.map_map,b,map_sum]

end HeightGeometry.Tower
