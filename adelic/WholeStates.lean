import PrimeProduct
import ProductStates

/-!
# A single finite alphabet for all the local counts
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

def matrixOver (S : Set J) : Matrix I J Alph :=
  (restrictColumns p S).map modD

def commonOutputs (S T : Set J) : Set (I → Alph) :=
  range (matrixOver p d S).mulVec ∩ range (matrixOver p d T).mulVec

def stateLog (S T : Set J) := Real.log (Nat.card ↥(commonOutputs p d S T))

theorem log_product (S T : Set J) :
    stateLog p d S T = ∑ w ∈ factors, logStates w p ex(w) S T := by
  classical
  obtain ⟨e,h⟩ := prime_split (F := F) d
  have eq := common_product e modD (fun w : ↥factors => Ideal.Quotient.mk prime(w.val)) h
    (restrictColumns p S) (restrictColumns p T)
  let B := fun w : HeightOneSpectrum (𝓞 F) => outputs w p ex(w) S ∩ outputs w p ex(w) T
  have card : Nat.card ↥(commonOutputs p d S T) = ∏ w : ↥factors, Nat.card ↥(B w.val) := eq
  have nz (w : HeightOneSpectrum (𝓞 F)) : (Nat.card ↥(B w) : ℝ) ≠ 0 := by
    let : Finite (𝓞 F ⧸ prime(w)) := quotient_finite _ _
    have : Nonempty ↥(B w) := ⟨0,⟨0,mulVec_zero _⟩,⟨0,mulVec_zero _⟩⟩
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [stateLog,card,Nat.cast_prod,Real.log_prod (fun w _ => nz w.val),
    ← Finset.sum_attach factors]
  rfl

def stateCost (ω : Site → ℝ) (t : ℝ) := stateLog p d left(z,ω,t) right(z,ω,t)

theorem cost_split (ω : Site → ℝ) (t : ℝ) :
    stateCost p d z ω t = ∑ w ∈ factors, cutCount w p ex(w) z ω t :=
  log_product p d _ _

end HeightGeometry.Tower
