import HNReconstruction

/-!
# Sparse and inexact observations

The closure of the scaled filtrations admits one reconstruction
procedure on every infinite set of distinct points. The same
procedure tolerates a vanishing average error. On the closure
the distances of the fibres tend to the global distance.
-/

noncomputable section
open ParabolicBundle LimitBundleFiltration CatZeroCone RankModule Filter Topology
open scoped NNReal

namespace JetGeometry

variable {K : Type} [Field K] [Infinite K] {M : RankModule K}
  {X : Type*} [CatZeroCone X] [WeightCone K M X] {Ω Ψ : LimitBundleFiltration X}
    (contact : ∀ {I : Type} [Fintype I] (ν : I ↪ OnePoint K) (z : I → X),
      ∀ {s}, s ∉ Set.range ν → ∀ {r : ℝ≥0}, r * Nat.card I ≤ 1+r →
        r * ‖hnFiltration ν z‖^2 ≤
          localParabolicDegree s (r • (hnFiltration ν z).fibre s) (hnFiltration ν z))

include contact

/-- The observations can have errors. Only their mean distance
from the true fibres has to tend to zero. -/
theorem inexact_reconstruction {D : Type*} {l : Filter D} [l.NeBot]
    {J : D → Type} [∀ n, Fintype (J n)] [∀ n, Nonempty (J n)]
    (μ : ∀ n, J n ↪ OnePoint K) (t : D → ℝ≥0)
    (pos : ∀ᶠ n in l, 0 < t n) (small : Tendsto t l (𝓝 0))
    (large : Tendsto (fun n => (Fintype.card (J n) : ℝ) * t n) l atTop)
    (x : ∀ n, J n → X) (error : Tendsto (fun n =>
      (∑ j, dist (x n j) (Ω.fibre (μ n j))) / Fintype.card (J n)) l (𝓝 0)) :
    Ω ∈ hnClosure X ↔ Tendsto (fun n => meanHNFiltration (x n) (μ n) (t n)) l (𝓝 Ω) := by
  constructor
  · intro member
    have lim := (hn_reconstruction μ t pos small large contact).mp member
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    have half : 0 < ε/2 := by positivity
    filter_upwards [pos,error.eventually_lt_const half,Metric.tendsto_nhds.mp lim _ half]
      with n hp err close
    exact lt_of_le_of_lt (dist_triangle _ (meanHNFiltration (fun j => Ω.fibre (μ n j))
      (μ n) (t n)) _) (by
        have first := (mean_stability (μ n) (x n) (fun j => Ω.fibre (μ n j)) hp).trans_lt err
        exact (add_lt_add first close).trans_eq (add_halves ε))
  intro lim
  exact mem_hnClosure_of_limit μ (fun n j => t n • x n j)
    (fun n => (Fintype.card (J n) * t n)⁻¹) lim

local notation "count" n:max => ((n + 1 : ℕ)^2)
local notation "step" n:max => (((n+1 : ℕ) : ℝ≥0)⁻¹)

/-- Use the first (n+1)² points at scale 1/(n+1). None of the
original marks need to be known or excluded. -/
theorem sparse_reconstruction (s : ℕ ↪ OnePoint K) :
    Ω ∈ hnClosure X ↔ Tendsto (fun n =>
      meanHNFiltration (fun j : Fin (count n) => Ω.fibre (s j)) (Fin.valEmbedding.trans s)
        (step n)) atTop (𝓝 Ω) := by
  have pos : ∀ᶠ n : ℕ in atTop, 0 < step n := Eventually.of_forall fun _ => by positivity
  have small : Tendsto (fun n : ℕ => step n) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have large : Tendsto (fun n : ℕ =>
      (Fintype.card (Fin (count n)) : ℝ) * (step n : ℝ)) atTop atTop := by
    have mass (n : ℕ) : (Fintype.card (Fin (count n)) : ℝ) * (step n : ℝ) = (↑(n+1 : ℕ) : ℝ) := by
      rw [Fintype.card_fin,Nat.cast_pow,NNReal.coe_natCast,sq,mul_assoc,
        mul_inv_cancel₀ (by positivity),mul_one]
    simp_rw [mass]
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  exact hn_reconstruction (J := fun n => Fin (count n))
    (fun _ => Fin.valEmbedding.trans s) _ pos small large contact

local notation "D" s:max => dist (Ω.fibre s) (Ψ.fibre s)

/-- Every infinite set detects the metric. An infinite set of
strictly smaller distances would give two limits that are too close. -/
theorem closure_distance (left : Ω ∈ hnClosure X) (right : Ψ ∈ hnClosure X) :
    Tendsto (fun s => D s) cofinite (𝓝 (dist Ω Ψ)) := by
  refine tendsto_order.mpr ⟨fun r hr => ?_,fun r hr =>
    Eventually.of_forall fun _ => (dist_fibre_le ..).trans_lt hr⟩
  by_contra many
  let B := {s | ¬ r < D s}
  have inf : B.Infinite := frequently_cofinite_iff_infinite.mp (not_eventually.mp many)
  let b : ℕ ↪ B := inf.natEmbedding
  let s := b.trans (Function.Embedding.subtype (· ∈ B))
  have small (j : ℕ) : D (s j) ≤ r := le_of_not_gt (b j).property
  have lim := ((sparse_reconstruction contact s).mp left).dist
    ((sparse_reconstruction contact s).mp right)
  refine hr.not_ge (le_of_tendsto' lim fun n => ?_)
  have pos : 0 < step n := by positivity
  refine (mean_stability _ _ _ pos).trans ((div_le_iff₀ (by positivity)).mpr ?_)
  grw [small]
  simp [mul_comm]

end JetGeometry
