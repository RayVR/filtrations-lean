import LogStates

/-!
# Local intersection dimension as an expectation

At a tied score both sides contain the column.
An integral in the threshold removes this convention.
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
open Discrete Discrete.PartitionProfile Gaussian
local notation "Vec" => ((Site →₀ ℝ) × ℝ)
variable (x : RealFiltration (A.M.Sub J)) (y : RealFiltration (A.M.Sub H))
  (g : J → LocalPerm) (z : J → Vec)
local notation "in₀(" A "," w ")" => (Windows.input (AdelicModel.toGaussianModel A) w)
variable (s : J → Label) {t : ℝ}
local notation "hit(" A "," s "," t ")" =>
  (RealFiltration.step (in₀(A,s)) t)
local notation "full" => (Real.log d * Fintype.card I)
variable {n : ℕ} [NeZero n]
local notation "X(" t ")" => hit(A,frames g z,t)
local notation "Y(" t ")" => hit(A,frames g (-z),(-t))
variable (onto : Function.Surjective p.mulVec) (τ : ℝ)
local notation "gen(" t ")" => (dim (Sub.map K(p) X(t) ⊓ Sub.map K(p) Y(t)))
local notation "score(" d "," t ")" => (cutValue A p p d X(t) Y(t))
local notation "Res(" n ")" => (𝓞 F ⧸ (HeightOneSpectrum.asIdeal v)^n)
local notation "mod₀(" n ")" => (Ideal.Quotient.mk ((HeightOneSpectrum.asIdeal v)^n))
local notation "red(" n "," p ")" => (Matrix.map p mod₀(n))
open ProbabilityTheory
local notation "st(" u "," t ")" => (RealFiltration.step (GaussianModel.filtration (AdelicModel.toGaussianModel A) (ofCoeffs u)) t)
local notation "V(" u ")" => (NNReal.mk (siteVariance u) siteVariance_nonneg)
variable (g₀ : LocalPerm)
local notation "common" => (fun _ : J => g₀)
local notation "at(" z "," t ")" => hit(A,frames common z,t)
local notation "left(" z "," ω "," t ")" => (Set.ofPred (fun j => t ≤ SiteLaw.score ω (z j)))
local notation "right(" z "," ω "," t ")" => (Set.ofPred (fun j => SiteLaw.score ω (z j) ≤ t))

theorem local_states (t : ℝ) (onto : Function.Surjective p.mulVec)
    {ν : Measure (Site → ℝ)} [IsProbabilityMeasure ν] (lawν : FrameLaw A ν) :
    Integrable (fun ω => cutCount v p n z ω t) ν ∧
      (∫ ω, cutCount v p n z ω t ∂ν) =
        (n:ℝ) * v.logNorm *
          dim ((((r(n)).app at(z,t)).map p) ⊓ (((r(n)).app at((-z),(-t))).map p)) := by
  obtain ⟨l,e⟩ := one_side A v p z g₀ t lawν (n := n)
  obtain ⟨r,f⟩ := one_side A v p (-z) g₀ (-t) lawν (n := n)
  simp only [fun ω => cut_count v p z ω t onto (n := n)]
  refine ⟨(l.add r).sub (integrable_const _),?_⟩
  rw [integral_sub (f := fun ω => sideCount v p n z ω t + sideCount v p n (-z) ω (-t))
    (l.add r) (integrable_const _),integral_add l r,e,f,
    integral_const,probReal_univ,one_smul,joint_rank A v p common z onto,mul_sub,mul_add]

open Gaussian.RankFamily
variable {μ : (RankFamily F → ℝ) →ₗ[ℝ] ℝ} (h : Slopes.Admissible μ)
  {η : (Slopes.family h).model.Definable → ℝ}
  (hη : Prices.Allowed (Slopes.family h).localLattices η)
local notation "T₀" => (gaussianMeanSlope (And.left h) (And.left (And.right h)))
local notation "A₀" => (Prices.realize (Slopes.family h) hη)

theorem gaussian_law (u : Site →₀ ℝ) (b : ℝ) :
    dim (((A₀).filtration (ofCoeffs u)).step b) =
      (gaussianReal 0 V(u)).real (Ici b) := by
  simpa only [one_smul] using! Edge.model_law (1:LocalPerm) u h.1 h.2.1 b

theorem gaussian_frame : FrameLaw A₀ SiteLaw.law := by
  intro u b
  rw [SiteLaw.projection]
  exact gaussian_law h hη _ _

end HeightGeometry.Tower
