import ProductBound
import CopyCorrelation

/-!
# Excess above the conditional product

An invariant subspace bounds the excess for any two
one-coordinate tests. The least uniform bound can be
computed with two copies of a single finite diagram.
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

theorem avg_swap : avg(U,V) = avg(V,U) :=
  integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

include dens

theorem unit_rank (X : W) (v : ℝ≥0) : 0 ≤ w X v ∧ w X v ≤ 1 := by
  simpa only [Fintype.card_unit,Nat.cast_one] using (dens X).2.1 v

include events

theorem avg_valuation (X Y : W) :
    avg((X ⊔ Y),V) + avg((X ⊓ Y),V) = avg(X,V) + avg(Y,V) := by
  simpa only [Sub.mapSup_one,Sub.infComap_one] using
    (avg_relative A ρ events X V dens Y 1).symm

theorem avg_joint : Continuous (fun X : W => avg(X,X)) := by
  apply LipschitzWith.continuous (K := 2)
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  have a : dist avg(X,X) avg(Y,X) ≤ dist X Y := by
    simpa using! avg_lipschitz A ρ events X X dens Y
  have b : dist avg(X,Y) avg(Y,Y) ≤ dist X Y := by
    simpa using! avg_lipschitz A ρ events X Y dens Y
  rw [avg_swap A ρ X Y (w := w)] at b
  simpa only [NNReal.coe_ofNat,two_mul] using!
    (dist_triangle _ _ _).trans (add_le_add a b)

theorem residual_bound (X Y : W) : dim (X ⊓ Y) - avg(X,Y) ≤ gap(Y) := by
  rw [← rank_mean A ρ events (X ⊓ Y) dens,← rank_mean A ρ events Y dens,
    ← integral_sub (rank_integrable A ρ _ dens) (ranks_integrable A ρ _ _ dens),
    ← integral_sub (rank_integrable A ρ _ dens) (ranks_integrable A ρ _ _ dens)]
  apply integral_mono_ae ((rank_integrable A ρ _ dens).sub (ranks_integrable A ρ _ _ dens))
    ((rank_integrable A ρ _ dens).sub (ranks_integrable A ρ _ _ dens))
  filter_upwards [rank_mono A ρ (X ⊓ Y) dens inf_le_left,
    rank_mono A ρ (X ⊓ Y) dens inf_le_right] with v a b
  simp only [Pi.sub_apply]
  obtain ⟨l,h⟩ := unit_rank A ρ dens Y v
  linarith only [mul_le_mul_of_nonneg_right a l,
    mul_le_mul_of_nonneg_right b (sub_nonneg.mpr h)]

theorem excess_bound (X Y : W) :
    ∃ T : W, (∀ g : LocalPerm, L(g,T) = T) ∧ excess(X,Y) ≤ gap(T) := by
  obtain ⟨T,t,m,_⟩ := copy_minimum A X (fun B => avg(B,X))
    (avg_continuous A ρ events X dens) (fun B => avg_nonneg A ρ B X dens)
    (fun P Q => (avg_valuation A ρ events X dens P Q).le)
    (fun g B => avg_action A ρ events B X dens g)
  have e := m Y
  rw [fixed_overlap A X t,avg_swap A ρ T X (w := w),avg_swap A ρ Y X (w := w)] at e
  exact ⟨T,t,by linarith only [e,residual_bound A ρ events dens X T]⟩

theorem conditional_excess_iff (c : ℝ) :
    (∀ X : W, gen(X) → excess(X,X) ≤ c) ↔
      ∀ T : W, (∀ g : LocalPerm, L(g,T) = T) → gap(T) ≤ c := by
  constructor
  · intro h T t
    have k : IsClosed {X : W | excess(X,X) ≤ c} := isClosed_le
      (Continuous.sub (continuous_val.comp (show Continuous (fun X : W => ι(0,X) ⊓ ι(1,X)) by fun_prop)) (avg_joint A ρ events dens)) continuous_const
    have e : excess(T,T) ≤ c := closure_minimal (fun X x => h X x) k (A.dense Unit T)
    rwa [fixed_overlap A T t,inf_idem] at e
  intro r X _
  obtain ⟨T,t,e⟩ := excess_bound A ρ events dens X X
  exact e.trans (r T t)

end HeightGeometry.Frame
