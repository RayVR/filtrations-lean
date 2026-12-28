import ScaledBoxes

/-!
# Approximation of a real box by integral diagonal matrices

Choose a large R and round R / exp(lᵢ) up to mᵢ.
The scaled radii lie in [R, R exp(ε)]. The product
of the mᵢ supplies a common denominator for the inverse.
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

variable {I J : Type} [Fintype I] [Fintype J]

variable {H : Type} [Fintype H] {U : A.M.Sub J}
open AdelicModel Tensor
open scoped House
local notation "K(" p ")" => (Matrix.mapAlgebraMap F p)

open Finset

theorem round_box (l : J → ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ (m b : J → ℕ) (d : ℕ+) (t : ℝ), (∀ i, b i * m i = (d:ℕ)) ∧
      (∀ i, (m i:ℝ) * (l i).exp ≤ Real.exp (t+ε)) ∧
      ∀ i, (b i:ℝ) * Real.exp t ≤ d * (l i).exp := by
  classical
  let C := ∑ i, (l i).exp
  have nn : 0 ≤ C := sum_nonneg fun _ _ => (Real.exp_pos _).le
  have ge := sub_pos.mpr (Real.one_lt_exp_iff.mpr he)
  let R := 1 + C / (Real.exp ε - 1)
  have pos : 0 < R := by unfold R; positivity
  let m (i : J) := ⌈R / (l i).exp⌉₊
  let b (i : J) := ∏ j ∈ univ.erase i, m j
  have hv (i : J) : 0 < m i := Nat.ceil_pos.mpr (by positivity)
  let d : ℕ+ := ⟨∏ i, m i,prod_pos fun i _ => hv i⟩
  have div (i : J) : b i * m i = (d:ℕ) := prod_erase_mul _ _ (mem_univ i)
  refine ⟨m,b,d,Real.log R,div,fun i => ?_,fun i => ?_⟩
  · have le : (l i).exp ≤ C :=
      single_le_sum (f := fun j => (l j).exp) (fun j _ => (Real.exp_pos _).le) (mem_univ i)
    have z : C ≤ R * (Real.exp ε - 1) := by
      unfold R
      rw [add_mul,div_mul_cancel₀ _ ge.ne',one_mul]
      exact le_add_of_nonneg_left ge.le
    have u := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
      (div_nonneg pos.le (Real.exp_pos (l i)).le)).le (Real.exp_pos (l i)).le
    rw [add_mul,div_mul_cancel₀ _ (Real.exp_pos _).ne',one_mul] at u
    rw [Real.exp_add,Real.exp_log pos]
    exact u.trans (by linarith only [le,z])
  rw [Real.exp_log pos,← div,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (Real.exp_pos _)).mp (Nat.le_ceil _))
    (Nat.cast_nonneg _)

variable [DecidableEq J]
local notation "M(" m ")" => (Matrix.diagonal (fun i : J => (m i:𝓞 F)))

theorem diagonal_mass (m : J → ℕ) (l : J → ℝ) (i : J) :
    (∑ j, house (M(m) i j : F) * (l j).exp) = (m i:ℝ) * (l i).exp := by
  rw [Finset.sum_eq_single i]
  · simp [NumberField.house]
  · intro j _ ne
    simp [NumberField.house,Ne.symm ne]
  simp

omit [NumberField F] in
theorem diagonal_inverse (m b : J → ℕ) (d : ℕ+) (inv : ∀ i, b i * m i = (d:ℕ)) :
    M(b) * M(m) = (d:𝓞 F) • (1 : Matrix J J (𝓞 F)) := by
  rw [Matrix.diagonal_mul_diagonal,Matrix.smul_one_eq_diagonal]
  exact congrArg Matrix.diagonal (funext fun i => by rw [← Nat.cast_mul,inv])

end HeightGeometry.Tower
