import FrameProjections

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
open ProbabilityTheory
local notation "Ξ(" u ")" => (GaussianModel.filtration (AdelicModel.toGaussianModel A) (ofCoeffs u))
local notation "V(" u ")" => (NNReal.mk (siteVariance u) siteVariance_nonneg)
local notation "atSites" => (fun (ω : Site → ℝ) j => (Finsupp.linearCombination ℝ ω) (ξ j))

theorem frame_count {ν : Measure (Site → ℝ)} [IsProbabilityMeasure ν] (lawν : FrameLaw A ν) :
    Integrable (fun ω => logAt v p n a (atSites ω)) ν ∧
      (∫ ω, logAt v p n a (atSites ω) ∂ν) =
      (n:ℝ) * v.logNorm * dim (((r(n)).app inputs).map p) := by
  obtain ⟨D,d,c,t,b,all⟩ := Frame.closed_events A.toGaussianModel
  obtain ⟨Ω,m,P₀,E,h⟩ := FlatLaw.representation d t b (Frame.one A.toGaussianModel)
  obtain ⟨i,e⟩ := score_count A v p c all h ξ a (n:=n) d t
  have w := (joint_scores A all h ξ lawν).comp (measurable_logAt v p (n:=n) a)
  exact ⟨w.integrable_iff.mp i,w.integral_eq.symm.trans e⟩

end HeightGeometry.Tower
