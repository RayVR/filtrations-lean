import ResidualVariance
import DisjointArrays

/-!
# One coordinate against any number of rows

A diagonal test on finite diagrams gives an upper bound for
each column. Complementary frame events convert this upper
bound to equality at every generating step.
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

include dens events

theorem avg_complement {X Y : W} (h : IsCompl X Y) :
    avg(X,V) + avg(Y,V) = dim V := by
  rw [← avg_valuation A ρ events V dens,h.inf_eq_bot,h.sup_eq_top,
    avg_zero A ρ V dens,avg_top A ρ events V dens]
  simp

theorem conditional_step (X : W) (h : ∀ P : W, area(P,V) ≤ avg(P,V)) (z : X ∈ A.steps) :
    area(X,V) = avg(X,V) := by
  obtain ⟨D,d,c,t,b,s,l⟩ := minimal_flat A
  obtain ⟨⟨u,r⟩,rfl⟩ := z
  obtain ⟨g,ξ,rfl⟩ := u.exists_eq
  obtain ⟨Q,q,e⟩ := complementary A d c s l t b (s ξ r)
  have a := (split_iff (copy_compl A 0 e).inf_eq_bot ι(1,V)).mpr
    (cross_split A d c s l (s ξ r) q e V)
  rw [(C(1)).dim_app] at a
  have k : L(g,st(ξ,r)) = (A.filtration (g • ofCoeffs ξ)).step r :=
    congrArg (fun z : A.M.Filtration => z.step r)
      (A.filtration_smul (Symmetry.ofLocalPerm g) (ofCoeffs ξ)).symm
  change area(((A.filtration (g • ofCoeffs ξ)).step r),V) =
    avg(((A.filtration (g • ofCoeffs ξ)).step r),V)
  rw [← k,area_stable,avg_action A ρ events _ V dens]
  exact le_antisymm (h _) (by linarith only [a,h Q,avg_complement A ρ events V dens e])

include test

theorem conditional_area (P : W) : area(P,V) ≤ avg(P,V) := by
  rw [avg_swap A ρ P V (w := w)]
  apply sub_nonpos.mp
  suffices area(P,V) - avg(V,P) ≤ dim V * 0 by simpa using this
  refine power_bound (M := A.M) (fun {I} _ X => area(P,X) - avg(X,P)) ?_ ?_ 0 ?_ V
  · intro I K _ _ X p Y
    rw [Hom.app_mapSup,Hom.app_infComap]
    linarith only [part_modular ι(1,X) ι(1,Y) p ι(0,P),avg_relative A ρ events X P dens Y p]
  · intro I _
    rw [Reduction.app_bot,bot_inf_eq,dim_bot,avg_zero A ρ P dens,sub_zero]
  intro X
  rw [Sub.pow_unit,inf_comm,avg_swap A ρ X P (w := w),mul_zero]
  obtain ⟨Y,y,k⟩ := excess_bound A ρ events dens P X
  exact k.trans ((conditional_excess_iff A ρ events dens 0).mp test Y y)

end HeightGeometry.Frame
