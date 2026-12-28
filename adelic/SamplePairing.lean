import JointTests

/-!
# A parabolic degree bound on a subsequence

Suppose the normalized filtrations of consecutive finite samples
converge to Ω. A lower bound for the parabolic degree of Ψ on
arbitrarily large samples gives a lower bound for its pairing
with Ω. Any fixed additive loss disappears in the limit.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration FiltrationCone
open CatZeroCone Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {s : ℕ ↪ OnePoint (𝓞 F)} {x : ℕ → A} {t : ℝ≥0}
  {Ω Ψ : LimitBundleFiltration A} {b d : ℝ}

/-- The comparison filtration need only have finite degree.
The inequality need only hold for infinitely many sample sizes. -/
theorem sample_pairing (pos : 0 < t) (lim : Tendsto (mean s x t) atTop (𝓝 Ω))
    (finite : Ψ.HasFiniteDegree)
    (hit : ∃ᶠ n in atTop, mass t n * b - d ≤
      parabolicDegree (markedPointEmbedding (block s n).injective)
        (fun j => t • x (n+j)) Ψ) :
    b ≤ ⟪Ψ,Ω⟫ := by
  have cont : Continuous (fun Z : LimitBundleFiltration A => ⟪Ψ,Z⟫) := by fun_prop
  have gain : Tendsto (fun n => b - d / mass t n) atTop (𝓝 b) := by
    simpa using (div_mass_zero t d).const_sub b
  refine le_of_tendsto_of_tendsto_of_frequently gain ((cont.tendsto Ω).comp lim) ?_
  refine hit.mono fun n hn => ?_
  have h := hn.trans (parabolicDegree_le_inner_hnFiltration _ _ finite)
  change b - d / mass t n ≤ ⟪Ψ,mean s x t n⟫
  rw [mean,meanHNFiltration,CatZeroCone.inner_smul_right,NNReal.coe_inv,NNReal.coe_mul,
    NNReal.coe_natCast,← div_eq_inv_mul]
  have positive : 0 < mass t n := by unfold mass; positivity
  rw [sub_div' positive.ne',mul_comm b]
  exact div_le_div_of_nonneg_right h positive.le

end JetGeometry
