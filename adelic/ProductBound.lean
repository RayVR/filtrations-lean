import RankProduct

/-!
# Stability of the expected product

A change of a column subspace by distance d alters the
expected product by at most d times the number of columns.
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

include dens

theorem avg_mono (B : A.M.Sub I) (l : U ≤ B) : avg(U,V) ≤ avg(B,V) := by
  apply integral_mono_ae (ranks_integrable A ρ U V dens) (ranks_integrable A ρ B V dens)
  filter_upwards [rank_mono A ρ U dens l] with v r
  exact mul_le_mul_of_nonneg_right r ((dens V).2.1 v).1

include events

theorem avg_diff (B : A.M.Sub I) (l : U ≤ B) :
    avg(B,V) - avg(U,V) ≤ (Fintype.card J : ℝ) * (dim B - dim U) := by
  have k := rank_integrable A ρ U dens
  have h := rank_integrable A ρ B dens
  rw [← integral_sub (ranks_integrable A ρ B V dens) (ranks_integrable A ρ U V dens),
    ← rank_mean A ρ events B dens,← rank_mean A ρ events U dens,← integral_sub h k,
    ← integral_const_mul]
  apply integral_mono_ae ((ranks_integrable A ρ B V dens).sub (ranks_integrable A ρ U V dens))
    ((h.sub k).const_mul _)
  filter_upwards [rank_mono A ρ U dens l] with v r
  simp only [Pi.sub_apply]
  rw [← sub_mul,mul_comm (Fintype.card J : ℝ)]
  exact mul_le_mul_of_nonneg_left ((dens V).2.1 v).2 (sub_nonneg.mpr r)

theorem avg_lipschitz (B : A.M.Sub I) :
    dist avg(U,V) avg(B,V) ≤ (Fintype.card J : ℝ) * dist U B := by
  rw [Real.dist_eq,MetricLattice.dist_eq]
  apply le_trans _ (avg_diff A ρ events (U ⊓ B) V dens (U ⊔ B) inf_le_sup)
  exact abs_sub_le_iff.mpr ⟨sub_le_sub (avg_mono A ρ U V dens _ le_sup_left)
    (avg_mono A ρ _ V dens _ inf_le_right),sub_le_sub (avg_mono A ρ B V dens _ le_sup_right)
    (avg_mono A ρ _ V dens _ inf_le_left)⟩

theorem avg_continuous : Continuous (fun X : A.M.Sub I => avg(X,V)) := by
  apply LipschitzWith.continuous (K := (Fintype.card J : ℝ≥0))
  exact LipschitzWith.of_dist_le_mul fun U B => by
    simpa only [NNReal.coe_natCast] using avg_lipschitz A ρ events U V dens B

end HeightGeometry.Frame
