import AdelicContact
import HNFibres

/-!
# Distances of arbitrary marked filtrations over a number field

The weights can be any points of one filtration cone. The two
finite sets of marks can be unrelated. The metric estimate
includes the marked points themselves.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration FiltrationCone CatZeroCone Filter Topology
open scoped NNReal

namespace JetGeometry

variable {F I J : Type} [Field F] [NumberField F] [Fintype I] [Fintype J] {A : FiltrationCone F}
  (ν : I ↪ OnePoint F) (μ : J ↪ OnePoint F) (z : I → A) (y : J → A)

local notation "h" => hnFiltration ν z
local notation "k" => hnFiltration μ y
local notation "D" s:max => dist (LimitBundleFiltration.fibre (h) s) (LimitBundleFiltration.fibre (k) s)

/-- The sum of the distance losses on the projective line is finite. -/
theorem adelic_fibre_distance :
    Summable (fun s => dist (h) (k) - D s) ∧
    Tendsto (fun s => D s) cofinite (𝓝 (dist (h) (k))) := by
  let n := Nat.card I + Nat.card J + 1
  let t := (n : ℝ≥0)⁻¹
  have pos : 0 < t := by unfold t n; positivity
  have scale (r : ℕ) (le : r ≤ n) : t * r ≤ 1 + t :=
    le_add_right (inv_mul_le_one_of_le₀ (by exact_mod_cast le) zero_le)
  have sum : Summable (fun s => dist (h) (k) - D s) := by
    refine summable_of_full_contact pos ?_ ?_
    · filter_upwards [(Set.finite_range ν).eventually_cofinite_notMem] with s off
      exact adelic_full_contact z off (scale _ (by unfold n; omega))
    · filter_upwards [(Set.finite_range μ).eventually_cofinite_notMem] with s off
      exact adelic_full_contact y off (scale _ (by unfold n; omega))
  exact ⟨sum,by simpa using sum.tendsto_cofinite_zero.const_sub (dist (h) (k))⟩

end JetGeometry
