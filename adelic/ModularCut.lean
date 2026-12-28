import FiniteLengths

/-!
# Common information at a finite denominator

A matrix on each side of a cut gives two images.
Take the length of their intersection at every prime power
in the denominator. The sum with normalized log weights
is the difference of three graph measurements.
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

def modularRank : ℝ :=
  ∑ w ∈ (divisor δ).support, w.normalizedLogNorm * imageLength A w p d U

def commonLength : ℝ :=
  if e : orderAt d v = 0 then 0 else
    let : NeZero (orderAt d v) := ⟨e⟩
    let r := (L).reduction (orderAt d v)
    orderAt d v * dim ((r.app U).map p ⊓ (r.app V).map q)

def cutValue : ℝ :=
  ∑ w ∈ (divisor δ).support, w.normalizedLogNorm * commonLength A w p q d U V

theorem common_length :
    commonLength A v p q d U V = imageLength A v p d U + imageLength A v q d V -
      imageLength A v (p.fromCols q) d (U.directSum V) := by
  unfold commonLength imageLength
  by_cases e : orderAt d v = 0
  · simp [e]
  let : NeZero (orderAt d v) := ⟨e⟩
  simp only [dite_eq_right e,reduced_sum]
  let r := (L).reduction (orderAt d v)
  let S := (r.app U).map p
  let T := (r.app V).map q
  have s : dim (S ⊔ T) + dim (S ⊓ T) = dim S + dim T := val_sup_add_val_inf S T
  rw [← mul_add,← mul_sub]
  exact congrArg ((orderAt d v:ℝ) * ·) (by linarith only [s])

theorem cut_identity :
    cutValue A p q d U V = modularRank A p d U + modularRank A q d V -
      modularRank A (p.fromCols q) d (U.directSum V) := by
  simp only [cutValue,common_length,mul_sub,mul_add,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,modularRank]

theorem cut_graphs [DecidableEq J] [DecidableEq H]
    (hU : IsDefinableFrom A.steps U) (hV : IsDefinableFrom A.steps V)
    (bp : ∀ i, mass (p i) ≤ (d:ℝ)) (bq : ∀ i, mass (q i) ≤ (d:ℝ))
    (bs : ∀ i, mass ((p.fromCols q) i) ≤ (d:ℝ)) :
    cutValue A p q d U V = graphDrop A p d U + graphDrop A q d V -
      graphDrop A (p.fromCols q) d (U.directSum V) := by
  rw [cut_identity,graph_finite A p d U hU bp,graph_finite A q d V hV bq,
    graph_finite A _ d _ (.directSum hU hV) bs]
  rfl

theorem cut_contact [DecidableEq I] (S T : A.M.Sub I) :
    cutValue A (1 : Matrix I I (𝓞 F)) 1 d S T =
      ∑ w ∈ (divisor δ).support, w.normalizedLogNorm *
        (A.lattices w).pairing.pair (RealFiltration.indicator S)
          ((orderAt d w:ℝ≥0) • RealFiltration.indicator T) := by
  apply Finset.sum_congr rfl
  intro w hw
  have e : orderAt d w ≠ 0 := by
    intro z
    exact (Finsupp.mem_support_iff.mp hw) (by rw [order_eq,z,Nat.cast_zero])
  rw [commonLength,dite_eq_right e]
  let : NeZero (orderAt d w) := ⟨e⟩
  simp only [Sub.map_one,contact]

end HeightGeometry.Tower
