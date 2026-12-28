import CopyOptimization
import ConditionalArrays

/-!
# A single frame is independent of any disjoint diagram given the variance

The first subspace is an event in the coefficient frame.
The second can use all profiles and arbitrary matrices.
No hypothesis on invariant subspaces outside the frame
is necessary.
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
local notation "rows(" I "," V ")" => (Sub.pi (Equiv.sigmaEquivProd I _)
  (fun _ => V))
local notation "cols(" U "," J ")" => (Sub.pi
  (Equiv.trans (Equiv.sigmaEquivProd J _) (Equiv.prodComm _ J)) (fun _ => U))
local notation "grid(" U "," V ")" => (cols(U,_) ⊓ rows(_,V))
local notation "block(" p "," J ")" => (Matrix.blockDiagonal (fun _ : J => p))

local notation "across(" U "," V ")" => (dim grid(ι(0,U),ι(1,V)))
local notation "diff(" U "," V ")" => (across(U,V) - avg(U,V))
variable {D : Sublattice (A.M.Sub Unit)} (d : D.IsDistributive)
  (closed : IsClosed (D : Set (A.M.Sub Unit)))
  (inside : ∀ ξ, (A.filtration (ofCoeffs ξ)).StepsIn D)
  (least : ∀ T : Sublattice (A.M.Sub Unit), IsClosed (T : Set (A.M.Sub Unit)) →
    (∀ ξ, (A.filtration (ofCoeffs ξ)).StepsIn T) → D ≤ T)

  (top : ⊤ ∈ D) (bot : ⊥ ∈ D)

  (vis : ∀ X ∈ D, (∀ g : LocalPerm, (A.action (Symmetry.ofLocalPerm g)).app X = X) →
    ∃ S, MeasurableSet S ∧ X = Z S)

theorem area_continuous : Continuous (fun P : W => area(P,V)) := by
  apply ((grid_continuous ι(1,V)).comp
    (show Continuous (fun X : W => ι(0,X)) by fun_prop)).congr
  intro X
  exact first_index _ _

theorem area_super (P Q : W) :
    area(P,V) + area(Q,V) ≤ area((P ⊔ Q),V) + area((P ⊓ Q),V) := by
  have e := grid_super ι(0,P) (1 : Matrix Unit Unit F) ι(0,Q) ι(1,V)
  rw [Sub.mapSup_one,Sub.infComap_one,← Hom.app_sup,← Hom.app_inf] at e
  simpa only [first_index] using! e

include events meet dens closed inside least top bot vis

theorem frame_area_le (P : W) (p : P ∈ D) : area(P,V) ≤ avg(P,V) := by
  let f (X : W) := avg(X,V) - area(X,V)
  have c : Continuous f := (avg_continuous A ρ events V dens).sub (area_continuous A V)
  have k (g : LocalPerm) (X : W) : f L(g,X) = f X := by
    unfold f
    rw [avg_action A ρ events X V dens,area_stable]
  have b : BddBelow (range f) := by
    refine ⟨-dim ι(1,V),?_⟩
    rintro _ ⟨X,rfl⟩
    exact (neg_le_neg (dim_mono (show ι(1,V) ⊓ ι(0,X).pow J ≤ ι(1,V) from inf_le_left))).trans
      (by unfold f; rw [sub_eq_add_neg]; exact le_add_of_nonneg_left (avg_nonneg A ρ X V dens))
  obtain ⟨X,x,h,u⟩ := copy_restricted A f c k closed top bot
    (fun i _ a => copy_in_frame A closed inside least i a) b (by
      intro X _ Y _
      unfold f
      linarith only [area_super A V X Y,avg_valuation A ρ events V dens X Y])
  obtain ⟨S,s,rfl⟩ := vis X x h
  have z : area((Z S),V) = mass(V,S) := by
    rw [(fixed_copy A h 0).trans (fixed_copy A h 1).symm,← Reduction.app_pow,← Hom.app_inf]
    exact (C(1)).dim_app part(V,(Z S))
  have l := u P p
  unfold f at l
  rw [avg_event A ρ events meet V dens S s,z,sub_self] at l
  exact sub_nonneg.mp l

include d

theorem frame_product (P : W) (p : P ∈ D) : area(P,V) = avg(P,V) := by
  obtain ⟨Q,q,e⟩ := complementary A d closed inside least top bot p
  have a := (split_iff (copy_compl A 0 e).inf_eq_bot ι(1,V)).mpr
    (cross_split A d closed inside least p q e V)
  rw [(C(1)).dim_app] at a
  exact le_antisymm (frame_area_le A ρ events meet V dens closed inside least top bot vis P p)
    (by linarith only [a,avg_complement A ρ events V dens e,
      frame_area_le A ρ events meet V dens closed inside least top bot vis Q q])

end HeightGeometry.Frame
