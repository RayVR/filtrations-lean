import FrameProduct

/-!
# Independence for the symmetric image of a frame

A moved frame may involve local permutations and arbitrary
rotations. A finite diagram with positive conditional excess
must lie outside every such frame.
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

local notation "action(" σ "," U ")" => apply₀((GaussianModel.action G σ),U)

include dens events meet d closed inside least top bot vis

theorem moved_product (P : W) (p : P ∈ D) (σ : Symmetry) :
    area(action(σ,P),V) = avg(action(σ,P),V) := by
  have b : ∀ g : LocalPerm, L(g,(⊥ : W)) = ⊥ := fun _ => Reduction.app_bot _
  obtain ⟨Q,q,g,h,_⟩ := transport_frame A d closed inside least top bot b σ P p 1
  simp only [map_one,Hom.one_app] at h
  rw [h,area_stable,avg_action A ρ events Q V dens,
    frame_product A ρ events meet V dens d closed inside least top bot vis Q q]

theorem mixed_witness (mem : ∀ S, MeasurableSet S → Z S ∈ D) :
    (∃ Y : W, (∀ g : LocalPerm, L(g,Y) = Y) ∧ Y ∉ D) →
    ∃ X : W, gen(X) ∧ avg(X,X) < overlap(X,X) ∧
      ∀ P ∈ D, ∀ σ : Symmetry, X ≠ action(σ,P) := by
  rintro ⟨Y,y,o⟩
  have nz : 0 < gap(Y) := by
    by_contra! n
    have r := (no_residual A ρ events meet dens Y).mp n
    obtain ⟨B,b,e⟩ := r
    exact o (e.symm ▸ mem B b)
  have bad : ¬ ∀ X : W, gen(X) → excess(X,X) ≤ 0 :=
    fun a => nz.not_ge ((conditional_excess_iff A ρ events dens 0).mp a Y y)
  push Not at bad
  obtain ⟨X,x,k⟩ := bad
  have a := sub_pos.mp k
  refine ⟨X,x,a,?_⟩
  rintro P p σ rfl
  have b := moved_product A ρ events meet action(σ,P) dens d closed inside least top bot vis P p σ
  rw [Sub.pow_unit,inf_comm] at b
  exact a.ne b.symm

end HeightGeometry.Frame
