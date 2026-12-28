import StrictEvents
import EventIndicators

/-!
# One event on which all column choices are fixed

Here the finite image count is constant. Multiplication
by the mass of the event gives its contribution to
the image dimension.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : HeightOneSpectrum (𝓞 F))
local notation "W" => (⊤ : A.M.Sub Unit)
local notation "L" => (LocalLattices.toIntegralStructure (A.lattices v))
local notation "P" => (LocalLattices.place (A.lattices v))
local notation "d(" a ")" => (a • (1 : Matrix Unit Unit (𝓞 F)))

variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
  (p : Matrix I J (𝓞 F)) (q : Matrix I H (𝓞 F)) (d : ℕ+)
  (U : A.M.Sub J) (V : A.M.Sub H)
open AdelicModel Tensor MeasureTheory
open scoped House
local notation "K(" p ")" => (Matrix.mapAlgebraMap F p)
local notation "r(" k ")" => (reduction L k)
local notation "δ" => (d:𝓞 F)
local notation "Mark" => (Discrete.PartitionProfile × ℝ)
variable {n : ℕ} [NeZero n] (S : A.M.Sub Unit) (p : Matrix I J (𝓞 F))
local notation "Q₀" => (adicQuotient (𝓞 F) P n)
local notation "R₀" => (reduction L n)
local notation "V₀" => (Reduction.app R₀ S)
local notation "Res(" n ")" => (𝓞 F ⧸ (HeightOneSpectrum.asIdeal v)^n)
local notation "mod₀(" n ")" => (Ideal.Quotient.mk ((HeightOneSpectrum.asIdeal v)^n))
local notation "red(" n "," p ")" => (Matrix.map p mod₀(n))
open Gaussian Discrete Discrete.PartitionProfile
variable {D : Sublattice (A.M.Sub Unit)}
  (closed : IsClosed (D : Set (A.M.Sub Unit)))
  (all : ∀ ξ, (A.filtration (ofCoeffs ξ)).StepsIn D)
local notation "st(" u "," t ")" => (RealFiltration.step (GaussianModel.filtration (AdelicModel.toGaussianModel A) (ofCoeffs u)) t)
local notation "step₀(" u "," t ")" => (Reduction.app R₀ st(u,t))
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : A.M.Sub Unit → Set Ω} (law : FlatLaw.Law D μ E)
  (U T : J → A.M.Sub Unit) (inside : ∀ j, U j ∈ D) (Z : A.M.Sub Unit)
local notation "sample" => (fun ω => logImage v (restrictColumns p (Set.ofPred fun j => ω ∈ E (U j))) n)
local notation "rank(" Z ")" =>
  ((n:ℝ) * (HeightOneSpectrum.logNorm v) *
    dim (Sub.map p (Sub.box fun j => Reduction.app R₀ (Z ⊓ U j))))

include law inside in
theorem decided_image (z : Z ∈ D) (dec : ∀ j, Z ≤ U j ∨ Z ⊓ U j = ⊥) :
    Integrable ((E Z).indicator sample) μ ∧
      (∫ ω, (E Z).indicator sample ω ∂μ) = rank(Z) := by
  classical
  let s := {j | Z ≤ U j}
  let q := restrictColumns p s
  let c := logImage v q n
  have e : (E Z).indicator sample =ᵐ[μ] (E Z).indicator (fun _ => c) := by
    filter_upwards [law.decide_on z U inside dec] with ω h
    by_cases w : ω ∈ E Z
    · rw [indicator_of_mem w,indicator_of_mem w,h w]
    rw [indicator_of_notMem w,indicator_of_notMem w]
  have i : Integrable ((E Z).indicator (fun _ => c)) μ :=
    (integrable_const _).indicator (law.1 _)
  refine ⟨i.congr e.symm,?_⟩
  have u : (fun j => (r(n)).app (Z ⊓ U j)) =
      (fun j => if j ∈ s then (r(n)).app Z else ⊥) := by
    funext j
    by_cases b : j ∈ s
    · rw [ite_eq_left b,inf_eq_left.mpr (show Z ≤ U j from b)]
    rw [ite_eq_right b,(dec j).resolve_left b,Reduction.app_bot]
  rw [integral_congr_ae e,integral_indicator (law.1 _),setIntegral_const,law.mass z,
    smul_eq_mul,mul_comm,u,image_restrict,power_count]

end HeightGeometry.Tower
