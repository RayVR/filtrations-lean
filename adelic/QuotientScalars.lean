import ScalarCost
import LocalSplit

/-!
# Scalars and congruent matrices in an adic quotient

A scalar of order e has normalized image length
max(0,n−e)/n on a reduced line of unit dimension.
The same fraction applies on every reduced subspace.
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

theorem quotient_annihilator {a : 𝓞 F} (h : a ∈ v.asIdeal^n) (x : (Q₀).Carrier) :
    a • x = 0 := by
  have z := map_step_adicFiltration_le (ι := Unit) («P» := P) (c := a) n
    ((A.lattices v).pow_le_annihilator n h) (-(n:ℝ))
  rw [adic_top n le_rfl,neg_add_cancel,adic_bot n (by norm_num)] at z
  have e := Sub.mem_bot.mp
    (Sub.map_le_iff_forall_onTuples_mem.mp z (fun _ => x) (Sub.mem_top _))
  simpa [onTuples_apply] using congrFun e ()

theorem quotient_congr {q : Matrix I J (𝓞 F)} (h : ∀ i j, p i j - q i j ∈ v.asIdeal^n)
    (U : (Q₀).Sub J) : U.map p = U.map q := by
  have e (x : J → (Q₀).Carrier) : onTuples p x = onTuples q x := by
    ext i
    rw [onTuples_apply,onTuples_apply]
    apply Finset.sum_congr rfl
    intro j _
    exact sub_eq_zero.mp ((sub_smul _ _ _).symm.trans (quotient_annihilator A v (h i j) (x j)))
  apply Sub.ext
  intro x
  simp only [Sub.mem_map,e]

open Classical in
def pivotPart (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) : ℝ :=
  if a ∈ v.asIdeal^n then 0 else 1 - (divisor a v : ℝ) / n

theorem scalar_fraction (a : 𝓞 F) :
    dim ((V₀).map d(a)) = pivotPart n v a * dim S := by
  classical
  unfold pivotPart
  split
  · rename_i h
    have w : (V₀).map d(a) = ⊥ := by
      rw [← Sub.map_zero (κ := Unit) V₀]
      apply quotient_congr
      intro i j
      simpa using h
    rw [w,dim_bot,zero_mul]
  rename_i hn
  have ne : a ≠ 0 := fun e => hn (e ▸ (v.asIdeal^n).zero_mem)
  obtain ⟨k,eq,mem⟩ := exists_divisor_eq a v
  have le : k ≤ n := le_of_not_gt fun h => hn (Ideal.pow_le_pow_right h.le mem)
  have r := scalar_length A v ne eq S le
  rw [length_image,scalar_on A ne] at r
  rw [eq,NNReal.coe_natCast]
  have nz : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp
  linarith only [r]

end HeightGeometry.Tower
