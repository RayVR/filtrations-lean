import StateSpace
import CommonImage

/-!
# The logarithm of the size of a cut state space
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

def outputs (n : ℕ) (S : Set J) : Set (I → Res(n)) :=
  range (red(n,restrictColumns p S)).mulVec

def logStates (n : ℕ) (S T : Set J) : ℝ :=
  Real.log (Nat.card ↥(outputs v p n S ∩ outputs v p n T))

omit [Fintype I] [Fintype J] [NumberField F] [NeZero n] in
theorem quotient_columns (S : Set J) :
    red(n,restrictColumns p S) = restrictColumns red(n,p) S := by
  classical
  ext i j
  by_cases h : j ∈ S <;> simp [restrictColumns,h]

omit [NeZero n] in
theorem output_log :
    Real.log (Nat.card (I → Res(n))) = (n:ℝ) * v.logNorm * Fintype.card I := by
  let : Finite Res(n) := quotient_finite v n
  rw [Nat.card_fun,quotient_size,Nat.card_eq_fintype_card,Nat.cast_pow,
    Nat.cast_pow,Real.log_pow,Real.log_pow,HeightOneSpectrum.logNorm,mul_comm]

omit [NeZero n] in
theorem log_states (S T : Set J) (cover : ∀ j, j ∈ S ∨ j ∈ T)
    (onto : Function.Surjective p.mulVec) :
    logStates v p n S T = logImage v (restrictColumns p S) n +
      logImage v (restrictColumns p T) n - (n:ℝ) * v.logNorm * Fintype.card I := by
  let : Finite Res(n) := quotient_finite v n
  have h := joint_size red(n,restrictColumns p S) red(n,restrictColumns p T)
    (by rw [quotient_columns,quotient_columns]
        exact restriction_span _ cover (Matrix.mulVec_surjective_map mod₀(n) onto))
  have i : (imageCard red(n,restrictColumns p S):ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have j : (imageCard red(n,restrictColumns p T):ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have e := congrArg (fun l : ℕ => (l:ℝ)) h
  simp only [Nat.cast_mul] at e
  have ne := left_ne_zero_of_mul (e.symm ▸ mul_ne_zero i j)
  rw [logStates,eq_sub_iff_add_eq,← output_log,outputs,outputs,logImage,logImage,
    ← Real.log_mul ne (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),e,Real.log_mul i j]

def cutCount (n : ℕ) (z : J → Vec) (ω : Site → ℝ) (t : ℝ) :=
  logStates v p n left(z,ω,t) right(z,ω,t)

omit [NeZero n] in
theorem cut_count (ω : Site → ℝ) (t : ℝ) (onto : Function.Surjective p.mulVec) :
    cutCount v p n z ω t = sideCount v p n z ω t +
      sideCount v p n (-z) ω (-t) - (n:ℝ) * v.logNorm * Fintype.card I := by
  rw [cutCount,log_states v p _ _ (fun j => le_total t (SiteLaw.score ω (z j))) onto,sideCount,sideCount]
  simp only [Pi.neg_apply,map_neg,neg_le_neg_iff]

end HeightGeometry.Tower
