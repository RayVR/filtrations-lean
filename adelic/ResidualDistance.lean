import ResidualVariance

/-!
# Distance to the variance events

For any one-coordinate subspace, take the set on which
its conditional dimension is at least one half. This is a
nearest variance event. The error lies between the expected
conditional variance and twice that number.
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

local notation "risk(" X "," Y "," v ")" =>
  (w X v + w Y v - 2 * (w X v * w Y v))
local notation "var(" X "," v ")" => (w X v - w X v * w X v)

include dens

theorem risk_integrable (X Y : W) : Integrable (fun v => risk(X,Y,v)) μ :=
  ((rank_integrable A ρ X dens).add (rank_integrable A ρ Y dens)).sub
    ((ranks_integrable A ρ X Y dens).const_mul 2)

theorem residual_integrable (X : W) : Integrable (fun v => var(X,v)) μ :=
  (rank_integrable A ρ X dens).sub (ranks_integrable A ρ X X dens)

include events

theorem mean_residual (X : W) : (∫ v, var(X,v) ∂μ) = gap(X) := by
  rw [integral_sub (rank_integrable A ρ X dens) (ranks_integrable A ρ X X dens),
    rank_mean A ρ events X dens]

include meet

theorem mean_risk (X : W) (S) (s : MeasurableSet S) :
    (∫ v, risk(X,(Z S),v) ∂μ) = dist X (Z S) := by
  have i : Integrable (fun v => w X v + w (Z S) v) μ :=
    (rank_integrable A ρ X dens).add (rank_integrable A ρ (Z S) dens)
  rw [integral_sub i ((ranks_integrable A ρ X (Z S) dens).const_mul 2)]
  simp only [integral_const_mul,
    integral_add (rank_integrable A ρ X dens) (rank_integrable A ρ (Z S) dens)]
  rw [rank_mean A ρ events X dens,rank_mean A ρ events (Z S) dens,
    avg_swap A ρ X (Z S) (w := w),avg_event A ρ events meet X dens S s,Sub.pow_unit,
    MetricLattice.dist_eq]
  change val _ + val _ - 2 * val _ = val _ - val _
  linarith only [val_sup_add_val_inf X (Z S)]

theorem variance_nearest (X : W) :
    ∃ S, MeasurableSet S ∧ dist X (Z S) ≤ 2 * gap(X) ∧
      ∀ B, MeasurableSet B → gap(X) ≤ dist X (Z B) ∧ dist X (Z S) ≤ dist X (Z B) := by
  let S := {v | 1 / 2 ≤ w X v}
  have s : MeasurableSet S := measurableSet_le measurable_const (dens X).1
  refine ⟨S,s,?_,fun B b => ⟨?_,?_⟩⟩
  · rw [← mean_risk A ρ events meet dens X S s,← mean_residual A ρ events dens X,
      ← integral_const_mul]
    apply integral_mono_ae (risk_integrable A ρ dens _ _)
      ((residual_integrable A ρ dens X).const_mul 2)
    filter_upwards [event_rank A ρ events meet dens S s] with v e
    obtain ⟨l,h⟩ := unit_rank A ρ dens X v
    by_cases k : v ∈ S
    · rw [e,indicator_of_mem k]
      change 1 / 2 ≤ w X v at k
      nlinarith only [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr h)]
    rw [e,indicator_of_notMem k]
    change ¬1 / 2 ≤ w X v at k
    nlinarith only [mul_nonneg l (sub_nonneg.mpr (le_of_not_ge k))]
  · rw [← mean_risk A ρ events meet dens X B b,← mean_residual A ρ events dens X]
    apply integral_mono_ae (residual_integrable A ρ dens X) (risk_integrable A ρ dens _ _)
    filter_upwards [event_rank A ρ events meet dens B b] with v e
    by_cases k : v ∈ B
    · rw [e,indicator_of_mem k]
      nlinarith only [sq_nonneg (1 - w X v)]
    rw [e,indicator_of_notMem k]
    nlinarith only [sq_nonneg (w X v)]
  rw [← mean_risk A ρ events meet dens X S s,← mean_risk A ρ events meet dens X B b]
  apply integral_mono_ae (risk_integrable A ρ dens _ _) (risk_integrable A ρ dens _ _)
  filter_upwards [event_rank A ρ events meet dens S s,event_rank A ρ events meet dens B b]
    with v e k
  rw [e,k]
  by_cases h : v ∈ S
  · rw [indicator_of_mem h]
    change 1 / 2 ≤ w X v at h
    by_cases r : v ∈ B
    · rw [indicator_of_mem r]
    rw [indicator_of_notMem r]
    linarith only [h]
  rw [indicator_of_notMem h]
  change ¬1 / 2 ≤ w X v at h
  by_cases r : v ∈ B
  · rw [indicator_of_mem r]
    linarith only [h]
  rw [indicator_of_notMem r]

theorem no_residual (X : W) :
    gap(X) ≤ 0 ↔ ∃ S, MeasurableSet S ∧ X = Z S := by
  obtain ⟨S,s,h,k⟩ := variance_nearest A ρ events meet dens X
  refine ⟨fun e => ⟨S,s,dist_eq_zero.mp (le_antisymm
    (by linarith only [h,e]) dist_nonneg)⟩,?_⟩
  rintro ⟨B,b,r⟩
  exact (k B b).1.trans (dist_eq_zero.mpr r).le

end HeightGeometry.Frame
