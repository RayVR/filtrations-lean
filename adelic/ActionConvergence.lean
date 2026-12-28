import InterlacedRotations
import ThresholdStability
import InvariantRotation

/-!
# Convergence on every subspace

Two sequences of symmetries that approach each other on
the generating filtrations also approach each other on
each subspace of every finite power. The assertion includes
steps at atoms.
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

open scoped NNReal
local notation "Rot(" c ")" => (GaussianModel.action G (Symmetry.rotation c))
local notation "R(" c "," X ")" => apply₀(Rot(c),X)
variable (c : UnitPair)

local notation "act(" σ "," X ")" => apply₀((GaussianModel.action G σ),X)
local notation "f(" x ")" => (GaussianModel.filtration G x)
local notation "gap(" k "," l "," X ")" =>
  (dist act(k,X) act(l,X))
local notation "gen(" X ")" => (IsDefinableFrom (GaussianModel.steps G) X)
variable (k l : ℕ → Symmetry)
  (near : ∀ x : PartitionProfile, Tendsto (fun n =>
    dist (A.filtration (k n • x)) (A.filtration (l n • x))) atTop (𝓝 0))

omit [NumberField F] in
private theorem both_lipschitz {M : RankModule F} (X Y : M.Sub I) (S T : M.Sub J)
    (p : Matrix J I F) :
    dist (X.mapSup p S) (Y.mapSup p T) + dist (X.infComap p S) (Y.infComap p T) ≤
      dist X Y + dist S T :=
  Premodule.dist_mapSup_add_dist_infComap_le (C := M.toPremodule)
    (A := X) (A' := Y) (B := S) (B' := T) (t := p)

include near

theorem close_diagram {X : A.M.Sub I} (x : gen(X)) :
    Tendsto (fun n => gap((k n),(l n),X)) atTop (𝓝 0) := by
  induction x with
  | of_mem a =>
    obtain ⟨⟨u,t⟩,rfl⟩ := a
    have e (σ : Symmetry) (s : ℝ) :
        (A.filtration (σ • u)).step s = act(σ,((A.filtration u).step s)) :=
      congrArg (fun z : A.M.Filtration => z.step s) (A.filtration_smul σ u)
    have z (σ : Symmetry) (s : ℝ) :
        val ((A.filtration (σ • u)).step s) = val ((A.filtration u).step s) := by
      rw [e]
      exact (A.action σ).dim_app ((A.filtration u).step s)
    have h := threshold_stability (RankModule.val_top_unit A.M) (A.filtration u)
      (fun n => A.filtration (k n • u)) (fun n => A.filtration (l n • u))
      (fun n => z _) (fun n => z _) (near u) t
    simpa only [e] using! h
  | bot => simp
  | top => simp
  | @mapSup _ _ _ _ P Q _ p _ a b =>
    refine squeeze_zero (g := fun n => gap((k n),(l n),P) + gap((k n),(l n),Q))
      (fun _ => dist_nonneg) (fun n => ?_) (by simpa only [zero_add] using! a.add b)
    rw [Hom.app_mapSup,Hom.app_mapSup]
    exact le_of_add_le_of_nonneg_left
      (both_lipschitz act((k n),P) act((l n),P) act((k n),Q) act((l n),Q) p) dist_nonneg
  | @infComap _ _ _ _ P Q _ p _ a b =>
    refine squeeze_zero (g := fun n => gap((k n),(l n),P) + gap((k n),(l n),Q))
      (fun _ => dist_nonneg) (fun n => ?_) (by simpa only [zero_add] using! a.add b)
    rw [Hom.app_infComap,Hom.app_infComap]
    exact le_of_add_le_of_nonneg_right
      (both_lipschitz act((k n),P) act((l n),P) act((k n),Q) act((l n),Q) p) dist_nonneg

theorem close_actions (X : A.M.Sub I) :
    Tendsto (fun n => gap((k n),(l n),X)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε h
  obtain ⟨Y,y,b⟩ := (A.dense I).exists_dist_lt X (show 0 < ε/3 from by positivity)
  filter_upwards [(close_diagram A k l near y).eventually
    (eventually_lt_nhds (show 0 < ε/3 from by positivity))] with n a
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  have t := dist_triangle act((k n),X) act((k n),Y) act((l n),X)
  have u := dist_triangle act((k n),Y) act((l n),Y) act((l n),X)
  rw [action_dist] at t
  rw [action_dist,dist_comm Y X] at u
  linarith only [a,b,t,u]

end HeightGeometry.Frame
