import HNReconstruction

/-!
# A criterion for membership in the closed cone

One fixed scale of full contact at infinitely many points
suffices for a filtration of finite degree. This criterion
uses no hypotheses on filtrations at other marks.
-/

noncomputable section
open ParabolicBundle LimitBundleFiltration CatZeroCone RankModule Filter Topology
open scoped NNReal

namespace JetGeometry

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] {t : ℝ≥0} {Ω : LimitBundleFiltration X}

/-- Full contact at infinitely many points gives an approximation
with squared error at most twice the degree divided by the mass. -/
theorem mem_of_frequent_contact (finite : Ω.HasFiniteDegree) (pos : 0 < t)
    (often : ∃ᶠ s in cofinite, t * ‖Ω‖^2 ≤ localParabolicDegree s (t • Ω.fibre s) Ω) :
    Ω ∈ hnClosure X := by
  let B := {s | t * ‖Ω‖^2 ≤ localParabolicDegree s (t • Ω.fibre s) Ω}
  have many : B.Infinite := frequently_cofinite_iff_infinite.mp often
  let u : ℕ ↪ B := many.natEmbedding
  let s := u.trans (Function.Embedding.subtype (· ∈ B))
  let ν (n : ℕ) : Fin (n+1) ↪ OnePoint K := Fin.valEmbedding.trans s
  let x (n : ℕ) (i : Fin (n+1)) := Ω.fibre (ν n i)
  have near (n : ℕ) : dist Ω (meanHNFiltration (x n) (ν n) t)^2 ≤
      2*Ω.degree / ((n+1:ℝ)*t) := by
    have h (i : Fin (n+1)) : t * ‖Ω‖^2 ≤ localParabolicDegree (ν n i) (t • x n i) Ω :=
      (u i.val).property
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← mul_assoc] at sum
    have gain := dist_meanHNFiltration_sq_le (x := x n) (ν := ν n) (e := Ω.degree)
      pos.ne' finite le_rfl (fun i => norm_fibre_le ..) (by
        rw [parabolicDegree,NNReal.coe_mul,NNReal.coe_natCast]
        exact sub_le_sub sum le_rfl)
    simpa using gain
  have lim : Tendsto (fun n => meanHNFiltration (x n) (ν n) t) atTop (𝓝 Ω) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    have rate : Tendsto (fun n : ℕ => 2*Ω.degree / ((n+1:ℝ)*t)) atTop (𝓝 0) := by
      simpa [div_mul_eq_div_div_swap,Function.comp_def] using
        (tendsto_const_div_atTop_nhds_zero_nat (2*Ω.degree / t)).comp (tendsto_add_atTop_nat 1)
    filter_upwards [rate.eventually_lt_const (pow_pos he 2)] with n small
    rw [dist_comm]
    exact lt_of_pow_lt_pow_left₀ 2 he.le ((near n).trans_lt small)
  exact mem_hnClosure_of_limit ν (fun n i => t • x n i)
    (fun n => (Fintype.card (Fin (n+1)) * t)⁻¹) lim

end JetGeometry
