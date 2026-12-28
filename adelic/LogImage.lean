import ScalarCount
import FiniteSplit

/-!
# The logarithm of the size of a finite image

The same pivot contributes once to the logarithm of
a cardinality and once to an abstract image dimension.
Both recurrences use the same residual matrix.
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

def logImage (n : ℕ) := Real.log (imageCard red(n,p))

omit [Fintype I] [NumberField F] [NeZero n] in
theorem log_congr {q : Matrix I J (𝓞 F)} (h : ∀ i j, p i j - q i j ∈ v.asIdeal^n) :
    logImage v p n = logImage v q n := by
  have e : red(n,p) = red(n,q) := by
    ext i j
    exact Ideal.Quotient.eq.mpr (h i j)
  rw [logImage,logImage,e]

omit [Fintype I] in
theorem split_count (Y : Matrix I J (𝓞 F)) (i : I) (j : J)
    (C : Matrix I Unit (𝓞 F)) (B : Matrix Unit J (𝓞 F)) (a : 𝓞 F)
    (row : ∀ k, Y i k = 0) (col : ∀ l, Y l j = 0) (ci : C i () = 1) (bj : B () j = 1) :
    logImage v (Y + C * (a • B)) n =
      n * v.logNorm * pivotPart n v a + logImage v Y n := by
  let : Finite Res(n) := quotient_finite v n
  have t : red(n,Y + C * (a • B)) =
      red(n,Y) + red(n,C) * ((mod₀(n)) a • red(n,B)) := by
    rw [show red(n,Y + C * (a • B)) = red(n,Y) + red(n,C * (a • B)) by
      ext; simp,Matrix.map_mul]
    congr 2
  have e := split_card red(n,Y) i j red(n,C) red(n,B) ((mod₀(n)) a)
    (by simp [row]) (by simp [col]) (by simp [ci]) (by simp [bj])
  unfold logImage
  rw [t,e,Nat.cast_mul,Real.log_mul _ _,scalar_count]
  · exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

end HeightGeometry.Tower
