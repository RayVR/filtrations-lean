import HeightShare

/-!
# Height inequalities with a variable scale

Allow the coefficient of the height to approach zero. This
keeps the local terms when the divisor grows faster than the
height scale. The argument uses lower semicontinuity before
it applies the change of scale.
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

theorem scaled_height_limit {ι : Type} [Fintype ι] {R : ℕ} {y : X}
    {w : ℕ → X.M.Filtration} (h : IsDefinableApproximation R y w)
    {a : ι → ℕ → ℝ} {e : ι → ℝ} {g d : ℕ → ℝ} {c l : ℝ}
    (low : ∀ i, ∀ᶠ k in U, a i k / H(k)^2 ≤ e i)
    (law : ∀ k, X.height (w k) ≤ ∑ i, a i k + g k)
    (pos : ∀ k, 0 ≤ d k) (rate : Tendsto d U (𝓝 l))
    (lim : Tendsto (fun k => d k * (g k / H(k)^2)) U (𝓝 c))
    (Λ : ℝ≥0) : l * lipschitzHeight Λ y ≤ l * (∑ i, e i) + c := by
  have below (ε : ℝ) (hε : 0 < ε) :
      l * (lipschitzHeight Λ y - ε) ≤ l * (∑ i, e i) + c := by
    refine le_of_tendsto_of_tendsto (rate.mul_const _) ((rate.mul_const _).add lim) ?_
    filter_upwards [h.eventually_lt_height (sub_lt_self _ hε),eventually_all.mpr low]
      with k lo hi
    change d k * _ ≤ d k * _ + d k * _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (pos k)
    apply lo.le.trans
    have bound := div_le_div_of_nonneg_right (law k) (sq_nonneg H(k))
    rw [add_div,sum_div] at bound
    exact bound.trans (add_le_add_left (sum_le_sum fun i _ => hi i) _)
  have moved (ε : ℝ) (hε : 0 < ε) :
      l * lipschitzHeight Λ y ≤ l * (∑ i, e i) + c + l * ε := by
    linarith only [below ε hε]
  simpa using le_apply_zero moved

end JetGeometry
