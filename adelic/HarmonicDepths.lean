import OptimalSamples
import Mathlib.Analysis.PSeries

/-!
# An infinite height in the closure of finite heights

The measured profile can be the sequence of harmonic
sums. Each marginal increment tends to zero. Their sum
has no finite upper bound.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Discrete.PartitionProfile Filter Topology
  ValuedModule RankModule RealFiltration Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open IsDedekindDomain Finset
open scoped House
local notation "U" => (hyperfilter ℕ)
local notation "H(" k ")" => ((Nat.factorial k : ℝ))

open scoped fwdDiff
local notation "resp(" p "," y "," d "," t ")" =>
  (BusemannPairing.excess (FiltrationCone.divisorPairing X p) y ((t : ℝ≥0) • d))

variable (X) in
theorem harmonic_depths :
    ∃ d : X, HeightLE d 0 ∧ ∀ p : ℕ, 1 < p →
    ∃ y : X, y ∈ closure {z : X | ∃ b, HeightLE z b} ∧ (∀ b, ¬ HeightLE y b) ∧
      ∀ n : ℕ, resp(p,y,d,n) = ∑ i ∈ range n, (1 / (i + 1) : ℝ) := by
  obtain ⟨d,hd,law⟩ := optimal_samples X
  refine ⟨d,hd,?_⟩
  intro p hp
  let f (n : ℕ) := ∑ i ∈ range n, (1 / (i + 1) : ℝ)
  have inc : Δ_[1] f = fun i : ℕ => 1 / ((i : ℝ) + 1) := by
    ext n
    simp [fwdDiff,f,sum_range_succ]
  have mono : Monotone f := monotone_nat_of_le_succ fun n => by
    unfold f
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (by positivity)
  have anti : Antitone (Δ_[1] f) := by
    rw [inc]
    intro i j ij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ ij)
  obtain ⟨y,mem,eq,cost⟩ := (law p hp f).mp
    ⟨by simp [f],mono,anti,by rw [inc]; exact tendsto_one_div_add_atTop_nhds_zero_nat⟩
  refine ⟨y,mem,?_,eq⟩
  intro b hy
  have large : Tendsto f atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨n,h⟩ := (large.eventually (eventually_gt_atTop b)).exists
  exact h.not_ge ((cost b).mp hy n)

variable (X) in
theorem finite_heights_not_closed : ¬ IsClosed ({z : X | ∃ b, HeightLE z b}) := by
  obtain ⟨d,_,law⟩ := harmonic_depths X
  obtain ⟨y,mem,off,_⟩ := law 2 (by decide)
  intro closed
  rw [closed.closure_eq] at mem
  obtain ⟨b,h⟩ := mem
  exact off b h

end JetGeometry
