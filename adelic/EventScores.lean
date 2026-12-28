import EventImage

/-!
# A single probability space for every prime and depth

Each outcome selects columns by their scores. Compute
the logarithm of the size of their finite image on
that outcome. Its mean is the local rank, in nats.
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
local notation "read₀(" u ")" => (FlatLaw.read E (GaussianModel.filtration
  (AdelicModel.toGaussianModel A) (ofCoeffs u)))
variable (ξ : J → Site →₀ ℝ) (a : J → ℝ)
local notation "probes" => (fun ω j => read₀(ξ j) ω)
local notation "inputs" => (Sub.box (fun j => st(ξ j,a j)))

def logAt (n : ℕ) (a x : J → ℝ) : ℝ :=
  logImage v (restrictColumns p {j | a j ≤ x j}) n

open Classical in
omit [Fintype I] [NumberField F] [NeZero n] in
theorem measurable_logAt : Measurable (logAt v p n a) := by
  let mask (x : J → ℝ) (j : J) := if a j ≤ x j then true else false
  have m : Measurable mask := Measurable.of_eval fun j =>
    Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply j))
      measurable_const measurable_const
  let f (b : J → Bool) := logImage v (restrictColumns p {j | b j = true}) n
  have e : logAt v p n a = f ∘ mask := by
    ext x
    simp [logAt,f,mask]
  rw [e]
  exact (measurable_of_finite f).comp m

include all closed law in
theorem score_count (dis : D.IsDistributive) (top : ⊤ ∈ D) :
    Integrable (fun ω => logAt v p n a (probes ω)) μ ∧
      (∫ ω, logAt v p n a (probes ω) ∂μ) =
      (n:ℝ) * v.logNorm * dim (((r(n)).app inputs).map p) := by
  choose Y hY sep join part using fun j => strict_event A closed (ξ j) (a j) (all _)
  let X (j : J) := st(ξ j,a j)
  obtain ⟨i,e⟩ := event_image A v p law X Y (fun j => all _ _) dis hY join sep
    (fun j => part j v n) top
  have h (j) := law.level (all (ξ j)) (Frame.one A.toGaussianModel) (a j)
  have k : (fun ω => logImage v (restrictColumns p {j | ω ∈ E (X j)}) n) =ᵐ[μ]
      (fun ω => logAt v p n a (probes ω)) := by
    filter_upwards [ae_all_iff.mpr h] with ω t
    exact congrArg (fun s => logImage v (restrictColumns p s) n) (Set.ext fun j => t j)
  exact ⟨i.congr k,(integral_congr_ae k).symm.trans e⟩

end HeightGeometry.Tower
