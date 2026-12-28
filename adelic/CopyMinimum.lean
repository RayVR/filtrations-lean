import FullCopies
import RankMinimum

/-!
# Optimal overlap of disjoint copies

For any continuous invariant submodular cost with a lower
bound of zero, an invariant subspace attains the highest
overlap minus cost. This optimizer is the least one.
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

variable (U V : A.M.Sub I) (f : A.M.Sub I → ℝ) (cont : Continuous f)
  (nonneg : ∀ X, 0 ≤ f X)
  (sub : ∀ X Y, f (X ⊔ Y) + f (X ⊓ Y) ≤ f X + f Y)
  (stable : ∀ (g : LocalPerm) (X : A.M.Sub I),
    f ((A.action (Symmetry.ofLocalPerm g)).app X) = f X)
local notation "overlap(" U "," V ")" => (dim (ι(0,U) ⊓ ι(1,V)))
local notation "loss(" V ")" => (f V - overlap(U,V))

theorem joint_overlap (g : LocalPerm) : overlap(U,L(g,V)) = overlap(U,V) := by
  obtain ⟨k,r⟩ := separate_actions A ![1,g]
  have e := (Act(k)).dim_app (ι(0,U) ⊓ ι(1,V))
  rw [Hom.app_inf,r,r] at e
  simpa using! e

theorem fixed_overlap {Z : A.M.Sub I} (fix : ∀ g : LocalPerm, L(g,Z) = Z) :
    overlap(U,Z) = dim (U ⊓ Z) := by
  rw [(fixed_copy A fix 1).trans (fixed_copy A fix 0).symm,← Hom.app_inf]
  exact (C(0)).dim_app (U ⊓ Z)

theorem overlap_super (X Y : A.M.Sub I) :
    overlap(U,X) + overlap(U,Y) ≤ overlap(U,(X ⊔ Y)) + overlap(U,(X ⊓ Y)) := by
  let Z := ι(0,U)
  have k : Z ⊓ ι(1,X) ⊔ Z ⊓ ι(1,Y) ≤ Z ⊓ ι(1,(X ⊔ Y)) := by
    rw [Hom.app_sup]
    exact sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)
  have h := val_sup_add_val_inf (Z ⊓ ι(1,X)) (Z ⊓ ι(1,Y))
  rw [inf_inf_inf_comm,inf_idem,← Hom.app_inf] at h
  exact h.symm.le.trans (add_le_add_left (val_mono k) _)

include cont nonneg sub stable in
theorem copy_minimum :
    ∃ Z : A.M.Sub I, (∀ g : LocalPerm, L(g,Z) = Z) ∧
      (∀ V, loss(Z) ≤ loss(V)) ∧ ∀ V, loss(V) ≤ loss(Z) → Z ≤ V := by
  let r (V : A.M.Sub I) := loss(V)
  have c : Continuous r := cont.sub (continuous_val.comp (show Continuous
    (fun V : A.M.Sub I => ι(0,U) ⊓ ι(1,V)) from by fun_prop))
  have b : BddBelow (range r) := by
    refine ⟨-dim ι(0,U),?_⟩
    rintro _ ⟨V,rfl⟩
    exact (neg_le_neg (dim_mono (show ι(0,U) ⊓ ι(1,V) ≤ ι(0,U) from inf_le_left))).trans
      (by unfold r; rw [sub_eq_add_neg]; exact le_add_of_nonneg_left (nonneg V))
  have s (X Y) : r (X ⊔ Y) + r (X ⊓ Y) ≤ r X + r Y := by
    unfold r
    linarith only [sub X Y,overlap_super A U X Y]
  obtain ⟨Z,u,v⟩ := Optimization.least_minimum r c b s
  refine ⟨Z,fun g => ?_,u,v⟩
  have h : r L(g,Z) = r Z := by unfold r; rw [stable,joint_overlap]
  exact (eq_of_le_of_val_le (v _ h.le) ((Act(g)).dim_app Z).le).symm

end HeightGeometry.Frame
