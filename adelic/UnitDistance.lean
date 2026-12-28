import MarkDistance
import New.ModP.ParabolicBundle.HNFiltration.FullContact

/-!
# A uniform distance bound in the unit of each stage

Apply full contact before division by the unit. Rescale the
resulting estimate, so the bound uses the original norms.
-/

noncomputable section
open ParabolicBundle LimitBundleFiltration CatZeroCone RankModule
open scoped NNReal

namespace JetGeometry

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  {p : ℕ} [Fact p.Prime] {M : RankModule 𝔽̄_[p]}

/-- The entire filtration whose evaluations are hnFibreInUnit. -/
def hnInUnit (c : ℝ≥0) (ν : I ↪ OnePoint 𝔽̄_[p]) (z : I → M.Filtration) :=
  c⁻¹ • hnFiltration ν (fun i => c • z i)

variable {ν : I ↪ OnePoint 𝔽̄_[p]} {μ : J ↪ OnePoint 𝔽̄_[p]}
  {ρ : L ↪ OnePoint 𝔽̄_[p]} {c t : ℝ≥0}

theorem norm_in_unit (ν : I ↪ OnePoint 𝔽̄_[p]) (z : I → M.Filtration)
    (s : OnePoint 𝔽̄_[p]) (c : ℝ≥0) :
    ‖hnInUnit c ν z‖ = ‖hnFibreInUnit c ν z s‖ := by
  rw [hnInUnit,hnFibreInUnit,CatZeroCone.norm_smul,CatZeroCone.norm_smul,norm_fibre_hnFiltration]

/-- Use any common scale permitted by the two numbers of marks.
The bound is independent of both the residue field and the unit. -/
theorem unit_distance_bound (pos : 0 < c) (z : I → M.Filtration) (y : L → M.Filtration)
    (off : ∀ i j, ν i ≠ μ j) (off' : ∀ i j, ρ i ≠ μ j)
    (small : t * Nat.card I ≤ 1 + t) (small' : t * Nat.card L ≤ 1 + t) :
    t * (∑ j, (dist (hnInUnit c ν z) (hnInUnit c ρ y) -
      dist (hnFibreInUnit c ν z (μ j)) (hnFibreInUnit c ρ y (μ j)))) ≤
      (∑ i, ‖z i‖) + ∑ i, ‖y i‖ := by
  have le := mark_distance_bound (z := fun i => c • z i) (v := fun i => c • y i)
    (t := t) off off'
    (fun j => mul_norm_sq_le_localParabolicDegree _ (fun ⟨i,eq⟩ => off i j eq)
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Set.ncard_le_card _)) zero_le).trans small))
    (fun j => mul_norm_sq_le_localParabolicDegree _ (fun ⟨i,eq⟩ => off' i j eq)
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Set.ncard_le_card _)) zero_le).trans small'))
  simp only [CatZeroCone.norm_smul,← Finset.mul_sum,← mul_add] at le
  have gain := (le_add_of_nonneg_right dist_nonneg).trans le
  have nz : (c : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  simp only [hnInUnit,hnFibreInUnit,dist_smul_smul,← mul_sub,← Finset.mul_sum,NNReal.coe_inv]
  rw [mul_left_comm,inv_mul_le_iff₀ (by positivity : (0 : ℝ) < c)]
  exact gain

end JetGeometry
