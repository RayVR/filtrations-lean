import ConditionalRank

/-!
# Products of conditional dimensions

The expected product is modular in each argument and
invariant under local permutations. For a variance event
the product integral reduces to a restricted dimension.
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

theorem ranks_integrable : Integrable (fun v => w U v * w V v) μ :=
  (rank_integrable A ρ U dens).mul_bdd (c := (Fintype.card J : ℝ))
    (dens V).1.aestronglyMeasurable (Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg ((dens V).2.1 v).1]
      exact ((dens V).2.1 v).2)

theorem avg_nonneg : 0 ≤ avg(U,V) :=
  integral_nonneg fun v => mul_nonneg ((dens U).2.1 v).1 ((dens V).2.1 v).1

theorem avg_zero : avg((⊥ : A.M.Sub I),V) = 0 := by
  have e : w (⊥ : A.M.Sub I) =ᵐ[μ] fun _ => 0 :=
    rank_unique A ρ _ dens (integrable_const _) (fun _ _ => by simp [dim_bot])
  exact (integral_congr_ae (e.mul (EventuallyEq.rfl (f := w V)))).trans (by simp)

include events

theorem avg_top : avg((⊤ : A.M.Sub I),V) = dim (⊤ : A.M.Sub I) * dim V := by
  have e : w (⊤ : A.M.Sub I) =ᵐ[μ] fun _ => (Fintype.card I : ℝ) := by
    apply rank_unique A ρ _ dens (integrable_const _)
    intro S s
    rw [top_inf_eq,dim_pow,(events S s).2.1,setIntegral_const,smul_eq_mul,mul_comm]
  refine (integral_congr_ae (e.mul (EventuallyEq.rfl (f := w V)))).trans ?_
  simp only [Pi.mul_apply,integral_const_mul,rank_mean A ρ events V dens,dim_top]

theorem avg_action (g : LocalPerm) : avg(L(g,U),V) = avg(U,V) := by
  have e : w L(g,U) =ᵐ[μ] w U := by
    apply rank_unique A ρ _ dens (rank_integrable A ρ U dens)
    intro S s
    have r := (Act(g)).dim_app part(U,(Z S))
    rw [Hom.app_inf,Reduction.app_pow,(events S s).1 g] at r
    exact ((dens U).2.2 S s).trans r.symm
  exact integral_congr_ae (e.mul (EventuallyEq.rfl (f := w V)))

theorem avg_relative (B : A.M.Sub K) (p : Matrix K I F) :
    avg(U,V) + avg(B,V) = avg((U.mapSup p B),V) + avg((U.infComap p B),V) := by
  rw [← integral_add (ranks_integrable A ρ U V dens) (ranks_integrable A ρ B V dens),
    ← integral_add (ranks_integrable A ρ _ V dens) (ranks_integrable A ρ _ V dens)]
  apply integral_congr_ae
  filter_upwards [rank_relative A ρ events U B dens p] with v r
  simp only [← add_mul,r]

include meet

theorem event_rank (S) (s : MeasurableSet S) :
    w (Z S) =ᵐ[μ] S.indicator (fun _ => 1) := by
  apply rank_unique A ρ _ dens ((integrable_const _).indicator s)
  intro B b
  rw [setIntegral_indicator s,setIntegral_const,smul_eq_mul,mul_one,Sub.pow_unit,inf_comm (Z S),
    ← meet _ _ b s,(events _ (b.inter s)).2.1]

theorem avg_event (S) (s : MeasurableSet S) : avg((Z S),V) = mass(V,S) := by
  refine Eq.trans (integral_congr_ae (g := S.indicator (w V)) ?_)
    ((integral_indicator s).trans ((dens V).2.2 S s))
  filter_upwards [event_rank A ρ events meet dens S s] with v r
  by_cases b : v ∈ S <;> simp [r,b]

end HeightGeometry.Frame
