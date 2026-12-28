import MovedProduct

/-!
# The independence criterion for an adelic model

Conditional dimensions exist in all finite powers.
They give the exact disjoint-copy formula if one side
is an event in a single frame. They give the formula
for all pairs exactly when every invariant subspace
in one coordinate is a variance event. One finite
diagram outside all frames detects each failure.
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


variable (ρ : ProbabilityMeasure ℝ≥0)
  (law : Tower.FrameLaw A (rescaled ρ))
local notation "μ" => (ρ : Measure ℝ≥0)
local notation "product(" r "," U "," V ")" =>
  (MeasureTheory.integral (ρ : Measure ℝ≥0) (fun v => r U v * r V v))
local notation "gen(" U ")" => (IsDefinableFrom (GaussianModel.steps G) U)
local notation "overlap(" U "," V ")" => (dim (ι(0,U) ⊓ ι(1,V)))
local notation "area(" U "," V ")" => (dim (ι(1,V) ⊓ ValuedModule.Sub.pow ι(0,U) _))
local notation "rows(" I "," V ")" => (Sub.pi (Equiv.sigmaEquivProd I _)
  (fun _ => V))
local notation "cols(" U "," J ")" => (Sub.pi
  (Equiv.trans (Equiv.sigmaEquivProd J _) (Equiv.prodComm _ J)) (fun _ => U))
local notation "grid(" U "," V ")" => (cols(U,_) ⊓ rows(_,V))
local notation "block(" p "," J ")" => (Matrix.blockDiagonal (fun _ : J => p))

local notation "across(" U "," V ")" => (dim grid(ι(0,U),ι(1,V)))

local notation "action(" σ "," U ")" => apply₀((GaussianModel.action G σ),U)

include law

theorem independence :
    ∃ (D : Sublattice W) (Z : Set ℝ≥0 → W)
      (r : ∀ {H : Type} [Fintype H], A.M.Sub H → ℝ≥0 → ℝ),
      D.IsDistributive ∧ IsClosed (D : Set W) ∧ ⊤ ∈ D ∧ ⊥ ∈ D ∧
      (∀ ξ, (A.filtration (ofCoeffs ξ)).StepsIn D) ∧
      (∀ T : Sublattice W, IsClosed (T : Set W) →
        (∀ ξ, (A.filtration (ofCoeffs ξ)).StepsIn T) → D ≤ T) ∧
      (∀ S, MeasurableSet S → Z S ∈ D ∧ (∀ g : LocalPerm, L(g,(Z S)) = Z S) ∧
        dim (Z S) = Measure.real μ S ∧ IsCompl (Z S) (Z Sᶜ)) ∧
      (∀ S B, MeasurableSet S → MeasurableSet B → Z (S ∩ B) = Z S ⊓ Z B) ∧
      (∀ X ∈ D, (∀ g : LocalPerm, L(g,X) = X) → ∃ S, MeasurableSet S ∧ X = Z S) ∧
      (∀ {I : Type} [Fintype I] (U : A.M.Sub I), Measurable (r U) ∧
        (∀ v, 0 ≤ r U v ∧ r U v ≤ Fintype.card I) ∧
        ∀ S, MeasurableSet S → (∫ v in S, r U v ∂μ) = dim (U ⊓ (Z S).pow I)) ∧
      (∀ {J : Type} [Fintype J] (V : A.M.Sub J), ∀ P ∈ D, ∀ σ : Symmetry,
        area(action(σ,P),V) = product(r,action(σ,P),V)) ∧
      ((∀ Y : W, (∀ g : LocalPerm, L(g,Y) = Y) → Y ∈ D) ↔
        ∀ {I J : Type} [Fintype I] [Fintype J] (U : A.M.Sub I) (V : A.M.Sub J),
          across(U,V) = product(r,U,V)) ∧
      ((∃ Y : W, (∀ g : LocalPerm, L(g,Y) = Y) ∧ Y ∉ D) ↔
        ∃ X : W, gen(X) ∧ product(r,X,X) < overlap(X,X) ∧
          ∀ P ∈ D, ∀ σ : Symmetry, X ≠ action(σ,P)) := by
  obtain ⟨D,T,d,c,t,b,i,l,h,_,o,k⟩ := frame_center ρ A law
  obtain ⟨Z,z,m,v⟩ := variance_boolean ρ A t b h o k
  have a (S) (s : MeasurableSet S) := And.intro (z S s).2.1 (z S s).2.2.2
  obtain ⟨r,q⟩ := conditional_rank A ρ (Z := Z) a m
  have e : (∀ Y : W, (∀ g : LocalPerm, L(g,Y) = Y) → Y ∈ D) ↔
      ∀ Y : W, (∀ g : LocalPerm, L(g,Y) = Y) → ∃ S, MeasurableSet S ∧ Y = Z S := by
    refine ⟨fun g Y y => v Y (g Y y) y,fun g Y y => ?_⟩
    obtain ⟨S,s,rfl⟩ := g Y y
    exact (z S s).1
  refine ⟨D,Z,r,d,c,t,b,i,l,fun S s => ⟨(z S s).1,a S s⟩,m,v,q,
    fun {_} _ V => moved_product A ρ a m V q d c i l t b v,
    e.trans (conditional_factorization A ρ a m q),
    mixed_witness A ρ a m q d c i l t b v (fun S s => (z S s).1),?_⟩
  rintro ⟨X,x,lt,_⟩
  by_contra! n
  have u := (variance_test A ρ a m q).mpr (e.mp n) X x
  exact (sub_pos.mpr lt).not_ge u

end HeightGeometry.Frame
