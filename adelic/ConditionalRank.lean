import PartMass
import MassDensity

/-!
# Conditional dimension

Each subspace defines a bounded measurable function of
the variance. Its integral over a Borel set is the dimension
of the part on that set. This characterizes the function
almost everywhere. Each matrix identity holds almost
everywhere for the specified subspaces and matrix.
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

include events meet in
theorem conditional_rank :
    ∃ w : ∀ {H : Type} [Fintype H], A.M.Sub H → ℝ≥0 → ℝ,
      ∀ {H : Type} [Fintype H] (X : A.M.Sub H),
        Measurable (w X) ∧ (∀ v, 0 ≤ w X v ∧ w X v ≤ Fintype.card H) ∧
        ∀ S, MeasurableSet S → (∫ v in S, w X v ∂μ) = mass(X,S) := by
  have e {H : Type} [Fintype H] (X : A.M.Sub H) := mass_density μ (Fintype.card H)
    (fun S => mass(X,S)) (part_mass_bound A ρ events X)
    (part_mass_add A ρ events meet X) (by positivity)
  exact ⟨fun {_} _ X => (e X).choose,fun {_} _ X => (e X).choose_spec⟩

include dens

theorem rank_integrable : Integrable (w U) μ := by
  apply (integrable_const (Fintype.card I : ℝ)).mono' (dens U).1.aestronglyMeasurable
  exact Eventually.of_forall fun v => by
    rw [Real.norm_of_nonneg ((dens U).2.1 v).1]
    exact ((dens U).2.1 v).2

theorem rank_unique {f : ℝ≥0 → ℝ} (h : Integrable f μ)
    (e : ∀ S, MeasurableSet S → (∫ v in S, f v ∂μ) = mass(U,S)) :
    w U =ᵐ[μ] f :=
  Integrable.ae_eq_of_forall_setIntegral_eq _ _ (rank_integrable A ρ U dens) h
    (fun S s _ => ((dens U).2.2 S s).trans (e S s).symm)

theorem rank_mono {Y : A.M.Sub I} (l : U ≤ Y) : w U ≤ᵐ[μ] w Y := by
  refine ae_le_of_forall_setIntegral_le (rank_integrable A ρ U dens)
    (rank_integrable A ρ Y dens) ?_
  intro S s _
  rw [(dens U).2.2 S s,(dens Y).2.2 S s]
  exact dim_mono (inf_le_inf_right _ l)

include events

theorem rank_mean : (∫ v, w U v ∂μ) = dim U := by
  have e := (dens U).2.2 univ MeasurableSet.univ
  rwa [Measure.restrict_univ,variance_univ A ρ events,Sub.top_pow,inf_top_eq] at e

theorem rank_relative (p : Matrix J I F) :
    ∀ᵐ v ∂μ, w U v + w V v = w (U.mapSup p V) v + w (U.infComap p V) v := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq
    (fun v => w U v + w V v) (fun v => w (U.mapSup p V) v + w (U.infComap p V) v)
    ((rank_integrable A ρ U dens).add (rank_integrable A ρ V dens))
    ((rank_integrable A ρ _ dens).add (rank_integrable A ρ _ dens)) ?_
  intro S s _
  rw [integral_add (rank_integrable A ρ U dens).integrableOn
      (rank_integrable A ρ V dens).integrableOn,
    integral_add (rank_integrable A ρ _ dens).integrableOn (rank_integrable A ρ _ dens).integrableOn,
    (dens U).2.2 S s,(dens V).2.2 S s,(dens _).2.2 S s,(dens _).2.2 S s]
  exact part_mass_rank A ρ events U V p S s

end HeightGeometry.Frame
