import CodeRank
import FiniteSweep

/-!
# An exact finite code formula in a common frame

The code is the kernel of the reduced matrix. Its
cut rank over any coefficient field has the same
expected integral. Normalize the logarithm by the
degree of the number field.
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
local notation "principal" => (Ideal.span ({δ} : Set (𝓞 F)))
local notation "Alph" => (𝓞 F ⧸ principal)
local notation "modD" => (Ideal.Quotient.mk principal)
local notation "factors" => (Finsupp.support (divisor δ))
local notation "ex(" w ")" => (orderAt d w)
local notation "prime(" w ")" => (HeightOneSpectrum.asIdeal w ^ ex(w))
local notation "degF" => ((Module.finrank ℚ F) : ℝ)
variable (K : Type) [Field K]

theorem finite_alphabet : Finite Alph :=
  Ideal.finiteQuotientOfFreeOfNeBot _ (by rw [← Ideal.zero_eq_bot]; exact principal_ne d)

def rankAt (ω : Site → ℝ) (t : ℝ) : ℕ :=
  let : Finite Alph := finite_alphabet d
  codeRank (p.map modD) left(z,ω,t) K

omit [Fintype I] in
theorem code_value (ω : Site → ℝ) (t : ℝ)
    (h : ∀ j, SiteLaw.score ω (z j) ≠ t) :
    Real.log (rankAt p d z K ω t) = stateCost p d z ω t := by
  classical
  let : Finite Alph := finite_alphabet d
  have eq : (left(z,ω,t))ᶜ = right(z,ω,t) := by
    ext j
    change ¬ t ≤ SiteLaw.score ω (z j) ↔ SiteLaw.score ω (z j) ≤ t
    exact not_le.trans ⟨fun u => u.le,fun u => lt_of_le_of_ne u (h j)⟩
  have m (S : Set J) : matrixOver p d S = restrictColumns (p.map modD) S := by
    ext i j
    by_cases a : j ∈ S <;> simp [matrixOver,restrictColumns,a]
  rw [rankAt,code_rank,eq,stateCost,stateLog,commonOutputs,m,m]

open Gaussian.RankFamily
variable {μ : (RankFamily F → ℝ) →ₗ[ℝ] ℝ} (h : Slopes.Admissible μ)
  {η : (Slopes.family h).model.Definable → ℝ}
  (hη : Prices.Allowed (Slopes.family h).localLattices η)
local notation "T₀" => (gaussianMeanSlope (And.left h) (And.left (And.right h)))
local notation "A₀" => (Prices.realize (Slopes.family h) hη)

theorem frame_sweep (onto : Function.Surjective p.mulVec)
    {ν : Measure (Site → ℝ)} [IsProbabilityMeasure ν] (lawν : FrameLaw A ν) :
    arithmeticSweep A p d common z =
      (∫ ω, (∫ t, Real.log (rankAt p d z K ω t)) ∂ν) / degF := by
  have s : arithmeticSweep A p d common z =
      (∫ ω, (∫ t, stateCost p d z ω t) ∂ν) / degF := by
    rw [(state_average A p d z g₀ onto lawν).2]
    exact (mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr
      (Module.finrank_pos (R := ℚ) (M := F)).ne')).symm
  rw [s]
  refine congrArg (· / degF) (integral_congr_ae (Eventually.of_forall fun ω => ?_))
  have off : ∀ᵐ t : ℝ, ∀ j, SiteLaw.score ω (z j) ≠ t := by
    exact ae_all_iff.mpr fun j => ae_iff.mpr (by simp [eq_comm])
  exact integral_congr_ae (off.mono fun t e => (code_value p d z K ω t e).symm)

theorem code_sweep (onto : Function.Surjective p.mulVec) :
    arithmeticSweep A₀ p d common z =
      (∫ ω, (∫ t, Real.log (rankAt p d z K ω t)) ∂SiteLaw.law) / degF :=
  frame_sweep A₀ p d z g₀ K onto (gaussian_frame h hη)

end HeightGeometry.Tower
