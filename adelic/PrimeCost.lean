import PrimeDistance
import GridCost

/-!
# The cost of a marked system from one prime

Only the first argument of the lattice pairing uses the
unknown filtration. All second arguments have finite height.
For the cross term omit the finitely many evaluation points
that are themselves marks of the test.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Filter Topology
open scoped NNReal RealInnerProductSpace Matrix nonZeroDivisors

namespace JetGeometry
variable {F I : Type} [Field F] [NumberField F] [Fintype I] {A : FiltrationCone F}
open IsDedekindDomain Metric
variable {Ω Ψ : LimitBundleFiltration A}

variable {S : Set (OnePoint F)} {D : ℝ}

local notation "m(" J "," t ")" => ((Fintype.card J : ℝ) * (t : ℝ))

local notation "r(" n ")" => Real.toNNReal (1 + Real.log ((n : ℝ)+1)) ^ 2
local notation "u(" n ")" => (((n : 𝓞 F) : F) : OnePoint F)

variable (v : HeightOneSpectrum (𝓞 F)) (ν : I ↪ OnePoint F) (x : I → A) (t : ℝ≥0)

local notation "U" => hnFiltration ν (fun i => t • x i)

theorem prime_probe_height (hx : ∀ i, ∃ b, HeightLE (x i) b)
    {n : ℕ} (off : u(n) ∉ Set.range ν) :
    ∃ d, HeightLE ((r(n)) • (U).fibre (u(n))) d :=
  height_smul_finite (finite_height_fibre off (fun i => height_smul_finite (hx i) t)) _

/-- The supremum over integer observations and finite-height
probes gives the cost. The observation set may omit the marks. -/
theorem prime_cost_iff (mem : Ω ∈ heightClosure A) (hx : ∀ i, ∃ b, HeightLE (x i) b) :
    sampleCost Ω ν x t ≤ D ↔
      ∀ n : ℕ, u(n) ∉ Set.range ν → ∀ w : A, (∃ b, HeightLE w b) →
        ((∑ i, t * ‖x i‖^2) + m(I,t) *
          (2*v.pairing.pair (Ω.fibre (u(n))) w - ‖w‖^2)) / 2 -
          v.pairing.pair (Ω.fibre (u(n))) ((r(n)) • (U).fibre (u(n))) /
            ((r(n) : ℝ≥0) : ℝ) ≤ D := by
  have nn : 0 ≤ m(I,t) := by positivity
  constructor
  · intro cap n _ w _
    have pos : 0 < ((r(n) : ℝ≥0) : ℝ) := by
      have p : 0 < 1 + Real.log ((n : ℝ)+1) := add_pos_of_pos_of_nonneg zero_lt_one
        (Real.log_nonneg (le_add_of_nonneg_left (by positivity)))
      exact NNReal.coe_pos.mpr (pow_pos (Real.toNNReal_pos.mpr p) _)
    have a : 2*v.pairing.pair (Ω.fibre (u(n))) w - ‖w‖^2 ≤ ‖Ω‖^2 := by
      have h := v.pairing.pair_le_mul_sq_add_sq (Ω.fibre (u(n))) w
      rw [norm_fibre] at h
      linarith only [h]
    have b : ⟪Ω,U⟫ ≤ v.pairing.pair (Ω.fibre (u(n))) ((r(n)) • (U).fibre (u(n))) /
        ((r(n) : ℝ≥0) : ℝ) := by
      rw [le_div_iff₀ pos,mul_comm]
      refine le_trans ?_ (v.pairing.inner_le_pairing ..)
      rw [CatZeroCone.inner_smul_right,fibre_eq_limitFibre,fibre_eq_limitFibre]
      exact mul_le_mul_of_nonneg_left (inner_le_inner_limitFibre ..) pos.le
    rw [sampleCost] at cap
    linarith only [cap,mul_le_mul_of_nonneg_left a nn,b]
  intro tests
  have ok : (U) ∈ heightClosure A := by
    simpa only [one_smul] using height_ray ν (z := fun i => t • x i)
      (fun i => subset_closure (height_smul_finite (hx i) t)) 1
  refine le_of_tendsto ((prime_integers v mem ok).const_sub
    (((∑ i, t * ‖x i‖^2) + m(I,t) * ‖Ω‖^2) / 2)) ?_
  have points : Tendsto (fun n : ℕ => u(n)) atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact (OnePoint.coe_injective.comp
      (RingOfIntegers.coe_injective.comp Nat.cast_injective)).tendsto_cofinite
  filter_upwards [points.eventually (Set.finite_range ν).eventually_cofinite_notMem] with n off
  let y := Ω.fibre (u(n))
  let B := v.pairing.pair y ((r(n)) • (U).fibre (u(n))) / ((r(n) : ℝ≥0) : ℝ)
  let f (w : A) := ((∑ i, t * ‖x i‖^2) + m(I,t) * (2*⟪y,w⟫ - ‖w‖^2)) / 2 - B
  have fb : f y ≤ D := by
    refine closure_minimal (t := {w : A | f w ≤ D}) ?_
      (isClosed_le (show Continuous f by unfold f; fun_prop) continuous_const)
      (height_evaluation mem (u(n)))
    intro w hw
    have h := tests n off w hw
    change f w ≤ D
    unfold f B y
    linarith only [h,mul_le_mul_of_nonneg_left
      (v.pairing.inner_le_pairing (Ω.fibre (u(n))) w) nn]
  unfold f at fb
  rw [inner_self,show 2*‖y‖^2 - ‖y‖^2 = ‖y‖^2 by ring,show ‖y‖ = ‖Ω‖ from norm_fibre ..] at fb
  exact fb

end JetGeometry
