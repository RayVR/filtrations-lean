import ConditionalColumns
import ResidualDistance

/-!
# Conditional independence for all rectangular arrays

Three conditions are equivalent. All invariant subspaces in
one coordinate are variance events. No finite diagram has
excess overlap with its own copy. Every rectangular array
of row and column conditions on disjoint copies satisfies
the conditional product formula.
-/

noncomputable section
open NumberField RankModule ValuedModule ValuedLattice MetricLattice
  CompleteMetricLattice Filter Topology Discrete Discrete.PartitionProfile
  Gaussian Set
open MeasureTheory
open scoped NNReal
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

variable {K : Type} [Fintype K] (ρ : ProbabilityMeasure ℝ≥0)
  {Z : Set ℝ≥0 → A.M.Sub Unit}
  (events : ∀ S, MeasurableSet S →
    (∀ g : LocalPerm, (A.action (Symmetry.ofLocalPerm g)).app (Z S) = Z S) ∧
    dim (Z S) = (ρ : Measure ℝ≥0).real S ∧ IsCompl (Z S) (Z Sᶜ))
  (meet : ∀ S B, MeasurableSet S → MeasurableSet B → Z (S ∩ B) = Z S ⊓ Z B)
local notation "μ" => (ρ : Measure ℝ≥0)
local notation "part(" U "," X ")" => (U ⊓ ValuedModule.Sub.pow X _)
local notation "mass(" U "," S ")" => (dim part(U,(Z S)))
variable (U : A.M.Sub I) (V : A.M.Sub J)

variable {w : ∀ {H : Type} [Fintype H], A.M.Sub H → ℝ≥0 → ℝ}
  (dens : ∀ {H : Type} [Fintype H] (X : A.M.Sub H),
    Measurable (w X) ∧ (∀ v, 0 ≤ w X v ∧ w X v ≤ Fintype.card H) ∧
    ∀ S, MeasurableSet S → (∫ v in S, w X v ∂(ρ : Measure ℝ≥0)) =
      dim (X ⊓ (Z S).pow H))
local notation "avg(" U "," V ")" => (MeasureTheory.integral (ρ : Measure ℝ≥0) (fun v => w U v * w V v))

local notation "gen(" U ")" => (IsDefinableFrom (GaussianModel.steps G) U)
local notation "overlap(" U "," V ")" => (dim (ι(0,U) ⊓ ι(1,V)))
local notation "area(" U "," V ")" => (dim (ι(1,V) ⊓ ValuedModule.Sub.pow ι(0,U) _))
local notation "excess(" U "," V ")" => (overlap(U,V) - avg(U,V))
local notation "gap(" X ")" => (dim X - avg(X,X))

variable (test : ∀ X : A.M.Sub Unit, IsDefinableFrom A.steps X →
  dim ((A.action (Symmetry.copy 0)).app X ⊓ (A.action (Symmetry.copy 1)).app X) -
    (∫ v, w X v * w X v ∂(ρ : Measure ℝ≥0)) ≤ 0)
local notation "rows(" I "," V ")" => (Sub.pi (Equiv.sigmaEquivProd I _)
  (fun _ => V))
local notation "cols(" U "," J ")" => (Sub.pi
  (Equiv.trans (Equiv.sigmaEquivProd J _) (Equiv.prodComm _ J)) (fun _ => U))
local notation "grid(" U "," V ")" => (cols(U,_) ⊓ rows(_,V))
local notation "block(" p "," J ")" => (Matrix.blockDiagonal (fun _ : J => p))

local notation "across(" U "," V ")" => (dim grid(ι(0,U),ι(1,V)))
local notation "diff(" U "," V ")" => (across(U,V) - avg(U,V))

include events dens

include test in
theorem conditional_arrays : across(U,V) = avg(U,V) := by
  have c : IsClosed {X : A.M.Sub I | across(X,V) = avg(X,V)} :=
    isClosed_eq ((grid_continuous ι(1,V)).comp
      (show Continuous (fun X : A.M.Sub I => ι(0,X)) by fun_prop))
      (avg_continuous A ρ events V dens)
  refine closure_minimal ?_ c (A.dense I U)
  intro B b
  change across(B,V) = avg(B,V)
  apply sub_eq_zero.mp
  suffices diff(B,V) = dim B * 0 by simpa using this
  refine exact_diagram (M := A.M) (fun {K} _ X => diff(X,V)) ?_ ?_ 0 ?_ ?_ ?_ b
  · intro K D _ _ X p Y
    rw [Hom.app_mapSup,Hom.app_infComap]
    linarith only [grid_super ι(0,X) p ι(0,Y) ι(1,V),avg_relative A ρ events X V dens Y p]
  · intro K _
    rw [Reduction.app_bot,grid_bottom,avg_zero A ρ V dens,sub_zero]
  · intro P
    rw [first_index,mul_zero]
    exact sub_nonpos.mpr (conditional_area A ρ events V dens test P)
  · intro K _
    rw [Reduction.app_top,grid_top,(C(1)).dim_app,
      avg_top A ρ events V dens,sub_self,mul_zero]
  intro X x
  rw [first_index,conditional_step A ρ events V dens X
    (conditional_area A ρ events V dens test) x,sub_self,mul_zero]

theorem conditional_test :
    (∀ X : W, gen(X) → excess(X,X) ≤ 0) ↔
      ∀ {I J : Type} [Fintype I] [Fintype J] (U : A.M.Sub I) (V : A.M.Sub J),
        across(U,V) = avg(U,V) := by
  constructor
  · intro h I J _ _ U V
    exact conditional_arrays A ρ events U V dens h
  intro h X _
  have e := h X X
  rw [first_index,Sub.pow_unit,inf_comm] at e
  exact sub_nonpos.mpr e.le

include meet

theorem variance_test :
    (∀ X : W, gen(X) → excess(X,X) ≤ 0) ↔
      ∀ Y : W, (∀ g : LocalPerm, L(g,Y) = Y) → ∃ S, MeasurableSet S ∧ Y = Z S := by
  rw [conditional_excess_iff A ρ events dens 0]
  exact forall_congr' fun Y => forall_congr' fun _ => no_residual A ρ events meet dens Y

theorem conditional_factorization :
    (∀ Y : W, (∀ g : LocalPerm, L(g,Y) = Y) → ∃ S, MeasurableSet S ∧ Y = Z S) ↔
      ∀ {I J : Type} [Fintype I] [Fintype J] (U : A.M.Sub I) (V : A.M.Sub J),
        across(U,V) = avg(U,V) :=
  (variance_test A ρ events meet dens).symm.trans (conditional_test A ρ events dens)

end HeightGeometry.Frame
