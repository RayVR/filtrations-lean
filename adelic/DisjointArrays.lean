import ColumnBounds
import ArrayRank

/-!
# The product law for arrays in disjoint copies

Triviality of the invariant subspaces in one coordinate is
equivalent to the full product law. The dimension of the
arrays whose columns lie in the first copy of U and whose
rows lie in the second copy of V is then dim U times dim V.
One finite diagram and its own copy detect every failure.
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

local notation "overlap(" U "," V ")" => (dim (ι(0,U) ⊓ ι(1,V)))
local notation "area(" U "," V ")" => (dim (ι(1,V) ⊓ ValuedModule.Sub.pow ι(0,U) _))
local notation "gen(" U ")" => (IsDefinableFrom (GaussianModel.steps G) U)
variable (V : A.M.Sub J)
  (bound : ∀ U X : A.M.Sub Unit,
    dim ((A.action (Symmetry.copy 0)).app U ⊓ (A.action (Symmetry.copy 1)).app X) ≤ dim U * dim X)
local notation "rows(" I "," V ")" => (Sub.pi (Equiv.sigmaEquivProd I _)
  (fun _ => V))
local notation "cols(" U "," J ")" => (Sub.pi
  (Equiv.trans (Equiv.sigmaEquivProd J _) (Equiv.prodComm _ J)) (fun _ => U))
local notation "grid(" U "," V ")" => (cols(U,_) ⊓ rows(_,V))
local notation "block(" p "," J ")" => (Matrix.blockDiagonal (fun _ : J => p))

local notation "across(" U "," V ")" => (dim grid(ι(0,U),ι(1,V)))
local notation "agrees(" U "," V ")" => (across(U,V) = dim U * dim V)

theorem array_product (U : A.M.Sub I)
    (h : ∀ X : W, area(X,V) ≤ dim X * dim V) : agrees(U,V) := by
  have c : IsClosed {Y : A.M.Sub I | agrees(Y,V)} :=
    isClosed_eq ((grid_continuous ι(1,V)).comp
      (show Continuous (fun X : A.M.Sub I => ι(0,X)) by fun_prop))
      (continuous_val.mul continuous_const)
  refine closure_minimal ?_ c (A.dense I U)
  intro Y y
  change agrees(Y,V)
  refine exact_diagram (M := A.M) (fun {K} _ X => across(X,V)) ?_ ?_ (dim V) ?_ ?_ ?_ y
  · intro K L' _ _ P p Q
    rw [Hom.app_mapSup,Hom.app_infComap]
    exact grid_super _ _ _ _
  · intro K _
    rw [Reduction.app_bot,grid_bottom]
  · intro X
    rw [first_index]
    exact h X
  · intro K _
    rw [Reduction.app_top,grid_top,(C(1)).dim_app]
  intro X x
  rw [first_index]
  exact area_step A V X h x

theorem product_iff :
    (∀ Z : W, (∀ g : LocalPerm, L(g,Z) = Z) → dim Z = 0 ∨ dim Z = 1) ↔
      ∀ {I J : Type} [Fintype I] [Fintype J] (U : A.M.Sub I) (V : A.M.Sub J), agrees(U,V) := by
  constructor
  · intro e I J _ _ U V
    exact array_product A V U (area_bound A V (copy_product_bound A e))
  intro h Z z
  have t := h Z Z
  rw [first_index,Sub.pow_unit,fixed_copy A z,fixed_copy A z,inf_idem] at t
  have k : dim Z * (1 - dim Z) = 0 := by linarith only [t]
  exact (mul_eq_zero.mp k).imp id (fun p => (sub_eq_zero.mp p).symm)

theorem product_test :
    (∀ U : W, gen(U) → overlap(U,U) ≤ dim U ^ 2) ↔
      ∀ {I J : Type} [Fintype I] [Fintype J] (U : A.M.Sub I) (V : A.M.Sub J), agrees(U,V) := by
  constructor
  · intro q
    apply (product_iff A).mp
    intro Z z
    by_contra! w
    have l : 0 < dim Z := lt_of_le_of_ne (val_nonneg _) (Ne.symm w.1)
    have r : dim Z < 1 := lt_of_le_of_ne
      ((dim_mono (show Z ≤ ⊤ from le_top)).trans (by simp)) w.2
    obtain ⟨U,u,p⟩ := (nontrivial_iff A).mp ⟨Z,z,l,r⟩
    exact p.not_ge (q U u)
  intro h U _
  have t := h U U
  rw [first_index,Sub.pow_unit,inf_comm] at t
  exact t.le.trans (sq _).symm.le

end HeightGeometry.Frame
