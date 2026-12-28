import PrimeCost

/-!
# Degree from one prime on prescribed grids

Fix a prime and one grid of each positive size. The grid can be
chosen before the target filtration. For a given mass, divide it
equally among all the marks of a grid. A degree bound holds if
and only if every sufficiently large grid admits the local test
below. Its probes have finite height at the original scale.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Filter Topology
open scoped NNReal RealInnerProductSpace Matrix nonZeroDivisors

namespace JetGeometry
variable {F I : Type} [Field F] [NumberField F] [Fintype I] {A : FiltrationCone F}
open IsDedekindDomain Metric
variable {Ω Ψ : LimitBundleFiltration A}

local notation "r(" n ")" => Real.toNNReal (1 + Real.log ((n : ℝ)+1)) ^ 2
local notation "u(" n ")" => (((n : 𝓞 F) : F) : OnePoint F)

variable {D : ℝ}

/-- The order of quantifiers matters. Fix the total mass and
tolerance first. Then take an arbitrarily fine subdivision. -/
theorem prime_degree (v : HeightOneSpectrum (𝓞 F))
    (ν : ∀ n : ℕ, Fin (n+1) ↪ OnePoint F) (mem : Ω ∈ heightClosure A) :
    Ω.DegreeLE D ↔ ∀ M ε : ℝ, 0 < M → 0 < ε → ∀ᶠ n in atTop,
      let t := M.toNNReal / ((n+1 : ℕ) : ℝ≥0)
      ∃ x : Fin (n+1) → A, (∀ j, ∃ b, HeightLE (x j) b) ∧
        ∀ k : ℕ, u(k) ∉ Set.range (ν n) → ∀ w : A, (∃ b, HeightLE w b) →
          ((∑ j, t * ‖x j‖^2) + M *
            (2*v.pairing.pair (Ω.fibre (u(k))) w - ‖w‖^2)) / 2 -
          v.pairing.pair (Ω.fibre (u(k))) ((r(k)) •
            (hnFiltration (ν n) (fun j => t • x j)).fibre (u(k))) /
              ((r(k) : ℝ≥0) : ℝ) ≤ D + ε := by
  have mass {M : ℝ} (mp : 0 < M) (n : ℕ) :
      (Fintype.card (Fin (n+1)) : ℝ) *
        ((M.toNNReal / ((n+1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) = M := by
    rw [Fintype.card_fin,NNReal.coe_div,NNReal.coe_natCast,Real.coe_toNNReal _ mp.le,
      mul_div_cancel₀ _ (by positivity)]
  constructor
  · intro price M ε mp ep
    obtain ⟨δ,dp,uniform⟩ := uniform_sample_cost mem price mp ep
    have shrinks : Tendsto (fun n : ℕ => M.toNNReal / ((n+1 : ℕ) : ℝ≥0)) atTop (𝓝 0) :=
      by
        have lim : Tendsto (fun n : ℕ => (((n+1:ℕ) : ℝ≥0)⁻¹)) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        simpa only [div_eq_mul_inv,mul_zero] using lim.const_mul M.toNNReal
    filter_upwards [shrinks.eventually_le_const dp] with n small
    obtain ⟨x,hx,cap⟩ := uniform (ν n) (mass mp n) small
    refine ⟨x,hx,?_⟩
    have test := (prime_cost_iff v (ν n) x _ mem hx).mp
      (show sampleCost Ω (ν n) x (M.toNNReal / ((n+1 : ℕ) : ℝ≥0)) ≤ D + ε from cap.le)
    rw [mass mp n] at test
    exact test
  intro test
  refine degree_of_sample_cost fun M ε mp ep => ?_
  obtain ⟨n,x,hx,bd⟩ := (test M ε mp ep).exists
  refine ⟨n,M.toNNReal / ((n+1:ℕ) : ℝ≥0),ν n,x,
    div_pos (Real.toNNReal_pos.mpr mp) (by positivity),mass mp n,?_⟩
  rw [prime_cost_iff v (ν n) x _ mem hx,mass mp n]
  exact bd

end JetGeometry
