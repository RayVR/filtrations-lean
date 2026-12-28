import FixedGeometry

/-!
# Complementary subspaces in disjoint copies

A complementary pair in one copy splits the entire other
copy. In particular, every complement of an invariant
subspace is invariant and unique.
-/

noncomputable section
open NumberField RankModule ValuedModule ValuedLattice MetricLattice
  CompleteMetricLattice Filter Topology Discrete Discrete.PartitionProfile
  Gaussian Set
namespace HeightGeometry.Frame
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  {I J : Type} [Fintype I] [Fintype J]
local notation "G" => (AdelicModel.toGaussianModel A)
local notation "Act(" g ")" => (GaussianModel.action G (Symmetry.ofLocalPerm g))
local notation "C(" i ")" => (GaussianModel.action G (Symmetry.copy i))
local notation "apply₀(" f "," X ")" => (ValuedModule.Reduction.app (Hom.toReduction f) X)
local notation "L(" g "," X ")" => apply₀(Act(g),X)
local notation "ι(" i "," X ")" => apply₀(C(i),X)
local notation "W" => (A.M.Sub Unit)
local notation "Vec" => (Site →₀ ℝ)
local notation "st(" u "," t ")" => (RealFiltration.step (GaussianModel.filtration G (ofCoeffs u)) t)

local notation "part(" U "," X ")" => (U ⊓ ValuedModule.Sub.pow X _)
variable {X Y : A.M.Sub Unit} (sep : IsCompl X Y)
local notation "second(" X ")" => ι(1,X)
local notation "side(" U "," X ")" => part(ι(0,U),second(X))

theorem copy_compl (i : Fin 2) {P Q : W} (e : IsCompl P Q) :
    IsCompl ι(i,P) ι(i,Q) := by
  apply IsCompl.of_eq
  · rw [← Hom.app_inf,e.inf_eq_bot,Reduction.app_bot]
  rw [← Hom.app_sup,e.sup_eq_top,Reduction.app_top]

include sep

theorem other_step {Z : W} (z : Z ∈ A.steps) :
    ι(0,Z) ⊓ ι(1,X) ⊔ ι(0,Z) ⊓ ι(1,Y) = ι(0,Z) := by
  obtain ⟨D,d,c,t,b,s,l⟩ := minimal_flat A
  obtain ⟨⟨u,r⟩,rfl⟩ := z
  obtain ⟨g,ξ,rfl⟩ := u.exists_eq
  obtain ⟨Q,q,e⟩ := complementary A d c s l t b (s ξ r)
  have k (V : W) : ι(1,V) = ι(1,V) ⊓ ι(0,st(ξ,r)) ⊔ ι(1,V) ⊓ ι(0,Q) := by
    simpa only [Sub.pow_unit] using! (cross_split A d c s l (s ξ r) q e V).symm
  have j := JetGeometry.split_join (copy_compl A 0 e) (k X) (k Y)
  rw [(copy_compl A 1 sep).sup_eq_top,top_inf_eq,inf_comm ι(1,X),inf_comm ι(1,Y)] at j
  obtain ⟨w,m⟩ := separate_actions A ![g,1]
  have keep (V : W) : L(w,ι(1,V)) = ι(1,V) := by rw [m]; simp
  have move : L(w,ι(0,st(ξ,r))) = ι(0,((A.filtration (g • ofCoeffs ξ)).step r)) := by
    rw [m]
    exact congrArg (fun U : W => ι(0,U))
      (congrArg (fun z : A.M.Filtration => z.step r)
        (A.filtration_smul (Symmetry.ofLocalPerm g) (ofCoeffs ξ)).symm)
  have f := congrArg (fun V : W => L(w,V)) j.symm
  simp only [Hom.app_sup,Hom.app_inf,keep,move] at f
  exact f

theorem other_split (U : A.M.Sub I) : side(U,X) ⊔ side(U,Y) = ι(0,U) := by
  have k : IsClosed {V : A.M.Sub I | side(V,X) ⊔ side(V,Y) = ι(0,V)} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ k (A.dense I U)
  intro V v
  let s : Set W := (C(0)).app '' A.steps
  have f : IsDefinableFrom s ι(0,V) := IsDefinableFrom.app v C(0) (mapsTo_image _ _)
  have e := copy_compl A 1 sep
  apply split_definable e.inf_eq_bot e.sup_eq_top _ _ f
  rintro _ ⟨Z,z,rfl⟩
  exact other_step A sep z

theorem fixed_complement (h : ∀ g : LocalPerm, L(g,X) = X) {Z : W} (z : IsCompl X Z) :
    Z = Y ∧ ∀ g : LocalPerm, L(g,Z) = Z := by
  apply (copy_intersection A Z Y).mp
  have e := other_split A sep Z
  have k : IsCompl ι(0,X) ι(0,Z) := copy_compl A 0 z
  rw [Sub.pow_unit,Sub.pow_unit,fixed_copy A h 1,← fixed_copy A h 0,
    k.symm.inf_eq_bot,bot_sup_eq] at e
  apply eq_of_le_of_val_le (inf_eq_left.mp e)
  rw [show val ι(1,Y) = val Y from (C(1)).dim_app Y,
    show val ι(0,Z) = val Z from (C(0)).dim_app Z]
  have a := val_sup_add_val_inf X Y
  have b := val_sup_add_val_inf X Z
  rw [sep.sup_eq_top,sep.inf_eq_bot] at a
  rw [z.sup_eq_top,z.inf_eq_bot] at b
  linarith only [a,b]

end HeightGeometry.Frame
