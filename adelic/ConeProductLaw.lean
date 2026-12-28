import ProfileSums

/-!
# Two disjoint copies preserve products

The product of the generated cone with itself embeds
by the sum of two copies. The embedding preserves
addition, inner products and the squared product distance.
-/

noncomputable section
open Discrete Discrete.PartitionProfile CatZeroCone
open scoped CatZeroCone RealInnerProductSpace NNReal
namespace HeightGeometry.Frame

variable {K : Type} [Field K] {G : GaussianModel K} {x y z w : G.M.Filtration}
local notation "C(" i "," x ")" => (Symmetry.copy i • x)
local notation "R(" a "," x ")" => (Symmetry.rotation a • x)
local notation "self(" x ")" =>
  (GaussianModel.IsSelfSimilar (G := G) (fun c : ℝ≥0 => c • x))
local notation "dot(" a "," i ")" => ((UnitPair.toFun a i : ℝ≥0) : ℝ)
local notation "emb(" x "," y ")" => (C(0,x) ∔ C(1,y))

namespace ProfileSum

theorem pair (u : ProfileSum G x) (v : ProfileSum G y) :
    ProfileSum G emb(x,y) := join (u.image _) (v.image _)

theorem product (u : ProfileSum G x) (v : ProfileSum G y)
    (p : ProfileSum G z) (q : ProfileSum G w) :
    emb(x,y) ∔ emb(z,w) = emb((x ∔ z),(y ∔ w)) ∧
    ⟪emb(x,y),emb(z,w)⟫ = ⟪x,z⟫ + ⟪y,w⟫ := by
  have e : ⟪C(0,x) ∔ C(0,z),C(1,y) ∔ C(1,w)⟫ = 0 := by
    rw [← group_smul_coneAdd,← group_smul_coneAdd]
    exact (join u p).orthogonal (join v q)
  have r := rectangle_pair (a := C(0,x)) (b := C(0,z)) (c := C(1,y)) (d := C(1,w))
    (by rw [e,u.orthogonal v,u.orthogonal q,p.orthogonal v,p.orthogonal q]; norm_num)
  rw [group_smul_coneAdd,group_smul_coneAdd]
  refine ⟨r.1.symm,?_⟩
  rw [r.2,inner_group_smul,inner_group_smul,u.orthogonal q,
    CatZeroCone.inner_comm C(1,y),p.orthogonal v,add_zero,zero_add]

theorem product_dist (u : ProfileSum G x) (v : ProfileSum G y)
    (p : ProfileSum G z) (q : ProfileSum G w) :
    dist emb(x,y) emb(z,w) ^ 2 = dist x z ^ 2 + dist y w ^ 2 := by
  rw [dist_sq_eq,dist_sq_eq,dist_sq_eq,norm_coneAdd_sq,norm_coneAdd_sq,
    norm_group_smul,norm_group_smul,norm_group_smul,norm_group_smul,
    (product u v p q).2,u.orthogonal v,p.orthogonal q]
  ring

theorem rotate (u : ProfileSum G x) (a : UnitPair) :
    R(a,x) = emb((a 0 • x),(a 1 • x)) := by
  simpa only [one_smul,mul_one] using u.stable.rotation_smul a 1

theorem rotation_inner (u : ProfileSum G x) (v : ProfileSum G y) (a b : UnitPair) :
    ⟪R(a,x),R(b,y)⟫ =
      (dot(a,0)*dot(b,0) + dot(a,1)*dot(b,1)) * ⟪x,y⟫ := by
  rw [u.rotate,v.rotate,(product (u.scale _) (u.scale _) (v.scale _) (v.scale _)).2,
    inner_smul_smul,inner_smul_smul]
  ring

end ProfileSum
end HeightGeometry.Frame
