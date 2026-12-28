import GraphLength

/-!
# Restriction of a rank test to a subspace

On inputs (x,y,z) the matrix produces (p x + z,x + y).
The second coordinate has image U + S. Its kernel lets
x vary over U ∩ S, and z still ranges over T.
-/

noncomputable section
open ValuedModule RankModule Matrix MetricLattice
namespace HeightGeometry.Tower

variable {O I J H : Type} [CommRing O] {M : RankModule O}
  [Fintype I] [Fintype J] [Fintype H]

theorem kernel_with_zero (S : M.Sub J) (T : M.Sub H) (f : Matrix I J O) :
    (S.directSum T).infKer (f.fromCols (0 : Matrix I H O)) =
      (S.infKer f).directSum T := by
  apply Sub.ext
  intro x
  simp only [Sub.mem_infKer,Sub.mem_directSum,onTuples_fromCols,map_zero,
    LinearMap.zero_apply,add_zero]
  tauto

variable [DecidableEq I] [DecidableEq J] (p : Matrix I J O)

def cutMatrix : Matrix (I ⊕ J) ((J ⊕ J) ⊕ I) O :=
  ((p.fromCols 0).fromCols 1).fromRows (((1 : Matrix J J O).fromCols 1).fromCols 0)

theorem cutMatrix_onto : Function.Surjective (cutMatrix p).mulVec := by
  intro x
  refine ⟨Sum.elim (Sum.elim (fun _ => 0) (x ∘ Sum.inr)) (x ∘ Sum.inl),?_⟩
  rw [cutMatrix,fromRows_mulVec]
  simp only [fromCols_mulVec,Function.comp_def,Sum.elim_inl,Sum.elim_inr,
    one_mulVec,zero_mulVec,show (fun _ : J => (0:O)) = 0 from rfl,
    mulVec_zero,add_zero,zero_add]
  ext i
  cases i <;> rfl

omit [Fintype I] [Fintype J] in
theorem cutMatrix_base {K : Type} [CommRing K] [Algebra O K] :
    (cutMatrix p).mapAlgebraMap K = cutMatrix (p.mapAlgebraMap K) := by
  unfold cutMatrix Matrix.mapAlgebraMap
  rw [fromRows_map,fromCols_map,fromCols_map,fromCols_map,fromCols_map]
  simp

theorem cutMatrix_dim (U S : M.Sub J) (T : M.Sub I) :
    dim (((U.directSum S).directSum T).map (cutMatrix p)) =
      dim (U ⊔ S) + dim ((U ⊓ S).map p ⊔ T) := by
  have e := Sub.map_infKer_directSum U (1 : Matrix J J O) (1 : Matrix J J O) S 1
  rw [one_mul,Sub.map_one,Sub.map_one,Sub.infComap_one] at e
  have u : p.fromCols (0 : Matrix I J O) =
      p * ((1 : Matrix J J O).fromCols (0 : Matrix J J O)) := by
    rw [Matrix.mul_fromCols,Matrix.mul_one,Matrix.mul_zero]
  rw [cutMatrix,vertical_rank,map_sum,map_sum,Sub.map_one,Sub.map_one,
    Sub.map_zero,sup_bot_eq,kernel_with_zero,map_sum,Sub.map_one,u,← Sub.map_map,e]

end HeightGeometry.Tower
