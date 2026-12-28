import ContactDistance
import New.ModP.ParabolicBundle.HNFiltration.FullContact

/-!
# A summable distance estimate for Harder–Narasimhan filtrations

The public full contact theorem over the algebraic closure of a
finite field gives a fixed positive scale away from finitely many
marks. The variational estimates then recover the whole metric
from the distances on any infinite subset of the projective line.
-/

noncomputable section
open ParabolicBundle LimitBundleFiltration CatZeroCone RankModule Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] {I J : Type} [Fintype I] [Fintype J]

section

variable {ν : I ↪ OnePoint K} {μ : J ↪ OnePoint K} {z : I → X} {y : J → X}
local notation "h" => hnFiltration ν z
local notation "k" => hnFiltration μ y
local notation "D" s:max => dist (LimitBundleFiltration.fibre (h) s) (LimitBundleFiltration.fibre (k) s)

/-- A sufficient condition over any infinite field. The same
positive scale must work away from finitely many points. -/
theorem summable_of_full_contact {t : ℝ≥0} (pos : 0 < t)
    (hit : ∀ᶠ s in cofinite, t * ‖h‖^2 ≤ localParabolicDegree s (t • (h).fibre s) (h))
    (hit' : ∀ᶠ s in cofinite, t * ‖k‖^2 ≤ localParabolicDegree s (t • (k).fibre s) (k)) :
    Summable (fun s => dist (h) (k) - D s) := by
  rcases eq_or_ne (h) (k) with eq | ne
  · simp [eq]
  let B := {s | s ∉ Set.range ν ∧ s ∉ Set.range μ ∧
    t * ‖h‖^2 ≤ localParabolicDegree s (t • (h).fibre s) (h) ∧
    t * ‖k‖^2 ≤ localParabolicDegree s (t • (k).fibre s) (k)}
  have good : B ∈ (cofinite : Filter (OnePoint K)) :=
    (Set.finite_range ν).eventually_cofinite_notMem.and
      ((Set.finite_range μ).eventually_cofinite_notMem.and (hit.and hit'))
  refine (summable_subtype_and_compl (s := B)).mp
    ⟨?_,(mem_cofinite.mp good).summable (fun s => dist (h) (k) - D s)⟩
  have cpos : 0 < dist (h) (k) * t := mul_pos (dist_pos.mpr ne) (by exact_mod_cast pos)
  refine summable_of_sum_le (fun s => sub_nonneg.mpr (dist_fibre_le ..))
    (c := ((⟪h,k⟫ - parabolicDegree ν z (k)) + (⟪k,h⟫ - parabolicDegree μ y (h))) /
      (dist (h) (k) * t)) (fun S => ?_)
  let q : ↥S ↪ OnePoint K :=
    (Function.Embedding.subtype (· ∈ S)).trans (Function.Embedding.subtype (· ∈ B))
  have off (i : I) (j : ↥S) : ν i ≠ q j := fun eq => j.val.property.1 ⟨i,eq⟩
  have other (i : J) (j : ↥S) : μ i ≠ q j := fun eq => j.val.property.2.1 ⟨i,eq⟩
  have bound := contact_distance_loss (z := z) (v := y) (w := fun _ => t) off other
    (fun j => j.val.property.2.2.1) (fun j => j.val.property.2.2.2)
  rw [← Finset.mul_sum,← mul_assoc] at bound
  rw [le_div_iff₀ cpos,mul_comm,← Finset.sum_coe_sort S (fun s => dist (h) (k) - D s.val)]
  exact bound

end

section

variable {p : ℕ} [Fact p.Prime] {N : RankModule 𝔽̄_[p]}
  (ν : I ↪ OnePoint 𝔽̄_[p]) (μ : J ↪ OnePoint 𝔽̄_[p]) (z : I → N.Filtration) (y : J → N.Filtration)
local notation "h" => hnFiltration ν z
local notation "k" => hnFiltration μ y
local notation "D" s:max => dist (LimitBundleFiltration.fibre (h) s) (LimitBundleFiltration.fibre (k) s)

/-- Over the algebraic closure of a finite field, no contact or
agreement hypothesis is needed. The marks and weights may differ. -/
theorem hn_fibre_distance :
    Summable (fun s => dist (h) (k) - D s) ∧
    Tendsto (fun s => D s) cofinite (𝓝 (dist (h) (k))) ∧
    ((∃ᶠ s in cofinite, (h).fibre s = (k).fibre s) ↔ (h) = (k)) := by
  let n := Nat.card I + Nat.card J + 1
  let t := (n : ℝ≥0)⁻¹
  have pos : 0 < t := by unfold t n; positivity
  have scale (r : ℕ) (le : r ≤ n) : t * r ≤ 1 + t :=
    le_add_right (inv_mul_le_one_of_le₀ (by exact_mod_cast le) zero_le)
  have sum : Summable (fun s => dist (h) (k) - D s) := by
    refine summable_of_full_contact pos ?_ ?_
    · filter_upwards [(Set.finite_range ν).eventually_cofinite_notMem] with s off
      exact mul_norm_sq_le_localParabolicDegree z off
        (scale _ ((Set.ncard_le_card _).trans (by unfold n; omega)))
    · filter_upwards [(Set.finite_range μ).eventually_cofinite_notMem] with s off
      exact mul_norm_sq_le_localParabolicDegree y off
        (scale _ ((Set.ncard_le_card _).trans (by unfold n; omega)))
  have lim : Tendsto (fun s => D s) cofinite (𝓝 (dist (h) (k))) := by
    simpa using sum.tendsto_cofinite_zero.const_sub (dist (h) (k))
  refine ⟨sum,lim,fun eq => dist_eq_zero.mp ?_,fun eq => ?_⟩
  · exact tendsto_nhds_unique_of_frequently_eq lim tendsto_const_nhds
      (eq.mono fun s hs => dist_eq_zero.mpr hs)
  · exact (Eventually.of_forall fun s => congrArg (fun a => LimitBundleFiltration.fibre a s) eq).frequently

end

end JetGeometry
