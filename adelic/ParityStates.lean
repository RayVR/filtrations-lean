import CodeSweep
import PairSweep

/-!
# A single parity equation

If both sides of a cut contain a column, the remembered state
is one arbitrary residue. Otherwise it is zero.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : HeightOneSpectrum (𝓞 F))
variable {J : Type} [Fintype J] (d : ℕ+)
open AdelicModel Tensor MeasureTheory
local notation "δ" => (d:𝓞 F)
open Gaussian Discrete Discrete.PartitionProfile
local notation "Vec" => ((Site →₀ ℝ) × ℝ)
variable (z : J → Vec) (g₀ : LocalPerm)
local notation "common" => (fun _ : J => g₀)
local notation "left(" z "," ω "," t ")" => (Set.ofPred (fun j => t ≤ SiteLaw.score ω (z j)))
local notation "right(" z "," ω "," t ")" => (Set.ofPred (fun j => SiteLaw.score ω (z j) ≤ t))
local notation "principal" => (Ideal.span ({δ} : Set (𝓞 F)))
local notation "Alph" => (𝓞 F ⧸ principal)
local notation "modD" => (Ideal.Quotient.mk principal)
local notation "factors" => (Finsupp.support (divisor δ))
local notation "ex(" w ")" => (orderAt d w)
local notation "prime(" w ")" => (HeightOneSpectrum.asIdeal w ^ ex(w))
local notation "degF" => ((Module.finrank ℚ F) : ℝ)


open Branch
local notation "T" => (Unit ⊕ Unit)
local notation "row(" O ")" => (Matrix.of fun (_ : Unit) (_ : T) => (1:O))
local notation "w(" O ")" => (Matrix.of fun (_ : Unit) (_ : J) => (1:O))
local notation "bit" => ((2,0):Site)
local notation "std" => (Finsupp.single bit (Real.sqrt (Real.log 2))⁻¹)
local notation "Std(" ω ")" => (Finsupp.linearCombination ℝ ω std)
local notation "label(" u ")" => (pairOf (std,(0:ℝ)) ((0:Site →₀ ℝ),u))
local notation "sweep(" A "," d "," u ")" =>
  (arithmeticSweep A row(𝓞 F) d (fun _ => 1) label(u))

omit [NumberField F] in
theorem touched (n : ℕ) (S : Set J) (h : S.Nonempty) :
    outputs v w(𝓞 F) n S = univ := by
  classical
  obtain ⟨j,hj⟩ := h
  ext y
  refine ⟨fun _ => mem_univ _,fun _ => ⟨Pi.single j (y ()),?_⟩⟩
  ext i
  simp [Matrix.mulVec,dotProduct,restrictColumns,Pi.single_apply,hj]

omit [NumberField F] in
theorem untouched (n : ℕ) :
    outputs v w(𝓞 F) n (∅ : Set J) = {0} := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    apply mem_singleton_iff.mpr
    ext i
    simp [restrictColumns,Matrix.mulVec,dotProduct]
  rintro rfl
  exact ⟨0,mulVec_zero _⟩

open Classical

theorem parity_local (n : ℕ) (S R : Set J) :
    logStates v w(𝓞 F) n S R =
      if S.Nonempty ∧ R.Nonempty then (n:ℝ)*v.logNorm else 0 := by
  classical
  have null (U : Set J) : 0 ∈ outputs v w(𝓞 F) n U := ⟨0,mulVec_zero _⟩
  rw [logStates]
  split_ifs with h
  · rw [touched v n _ h.1,touched v n _ h.2,inter_univ,Nat.card_congr (Equiv.Set.univ _),
      output_log,Fintype.card_unit,Nat.cast_one,mul_one]
  by_cases s : S.Nonempty
  · rw [touched v n _ s,not_nonempty_iff_eq_empty.mp (fun k => h ⟨s,k⟩),
      untouched,univ_inter,Nat.card_unique,Nat.cast_one,Real.log_one]
  rw [not_nonempty_iff_eq_empty.mp s,untouched,inter_eq_left.mpr (singleton_subset_iff.mpr (null R)),
    Nat.card_unique,Nat.cast_one,Real.log_one]

theorem parity_state (S R : Set J) :
    stateLog w(𝓞 F) d S R =
      if S.Nonempty ∧ R.Nonempty then degF * Real.log d else 0 := by
  classical
  rw [log_product]
  simp_rw [parity_local]
  split_ifs with h
  · rw [← total_weight (F := F) d,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [HeightOneSpectrum.normalizedLogNorm]
    have ne : degF ≠ 0 := Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := F)).ne'
    field_simp
  simp

end HeightGeometry.Tower
