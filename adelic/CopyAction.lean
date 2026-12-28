import TwoLists

/-!
# Two copies of every subspace

Copying agrees with local permutations on each finite
diagram. The two copies admit independent local actions.
These statements hold on all finite powers.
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

theorem action_dist (f : A.M.Hom A.M) (X Y : A.M.Sub I) :
    dist (f.app X) (f.app Y) = dist X Y := by
  rw [MetricLattice.dist_eq,MetricLattice.dist_eq,← f.app_sup,← f.app_inf]
  exact congrArg₂ (· - ·) (f.dim_app _) (f.dim_app _)

theorem action_inj (f : A.M.Hom A.M) :
    Function.Injective (fun X : A.M.Sub I => f.app X) :=
  (Isometry.of_dist_eq (action_dist A f)).injective

theorem copy_on_diagram (i : Fin 2) {X : A.M.Sub I}
    (gen : IsDefinableFrom A.steps X) :
    ∀ᶠ s in atTop, L((relabelOn (indexCopy i) s),X) = ι(i,X) := by
  induction gen with
  | of_mem e =>
    obtain ⟨⟨x,t⟩,rfl⟩ := e
    filter_upwards [eventually_smul_eq_copy i x] with s h
    have k (f : Symmetry) : (A.action f).app ((A.filtration x).step t) =
        (A.filtration (f • x)).step t :=
      congrArg (fun z : A.M.Filtration => z.step t) (A.filtration_smul f x).symm
    rw [k,k]
    exact congrArg (fun y => (A.filtration y).step t) h
  | bot => exact Eventually.of_forall fun _ => by simp
  | top => exact Eventually.of_forall fun _ => by simp
  | mapSup _ p _ u v =>
    filter_upwards [u,v] with s a b
    rw [Hom.app_mapSup,Hom.app_mapSup,a,b]
  | infComap _ p _ u v =>
    filter_upwards [u,v] with s a b
    rw [Hom.app_infComap,Hom.app_infComap,a,b]

theorem fixed_copy {X : A.M.Sub I} (fixed : ∀ g : LocalPerm, L(g,X) = X) (i : Fin 2) :
    ι(i,X) = X := by
  have k : IsClosed {Y : A.M.Sub I | dist ι(i,Y) X = dist Y X} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have sub : {Y : A.M.Sub I | IsDefinableFrom A.steps Y} ⊆
      {Y : A.M.Sub I | dist ι(i,Y) X = dist Y X} := by
    intro Y y
    obtain ⟨s,h⟩ := (copy_on_diagram A i y).exists
    have t := action_dist A Act((relabelOn (indexCopy i) s)) Y X
    rwa [h,fixed _] at t
  have d : dist ι(i,X) X = dist X X := closure_minimal sub k (A.dense I X)
  exact dist_eq_zero.mp (d.trans (dist_self _))

theorem separate_actions (g : Fin 2 → LocalPerm) :
    ∃ k : LocalPerm, ∀ (i : Fin 2) {I : Type} [Fintype I] (X : A.M.Sub I),
      L(k,ι(i,X)) = ι(i,L((g i),X)) := by
  obtain ⟨k,w⟩ := exists_smul_copy g
  refine ⟨k,fun i I _ X => ?_⟩
  have e : Symmetry.ofLocalPerm k * Symmetry.copy i =
      Symmetry.copy i * Symmetry.ofLocalPerm (g i) :=
    Subtype.ext (funext (w i))
  have m := congrArg A.action e
  rw [map_mul,map_mul] at m
  exact congrArg (fun f : A.M.Hom A.M => f.app X) m

end HeightGeometry.Frame
