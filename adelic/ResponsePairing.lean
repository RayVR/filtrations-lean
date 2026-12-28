import ContactDistance
import LocalPairing
import BundleEmbedding

/-!
# What a family of local tests determines

For each finite marked system h, test a second filtration in
the direction of the fibres of h. The deviations from the global
pairing are summable. Pointwise comparison of all tests on an
infinite set therefore compares pairings on the closed cone.
-/

noncomputable section
open NumberField CatZeroCone ParabolicBundle LimitBundleFiltration Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F I : Type} [Field F] [NumberField F] [Fintype I] {A : FiltrationCone F}
  {Ω Ψ : LimitBundleFiltration A}

section

variable (ν : I ↪ OnePoint F) (z : I → A) {t : ℝ≥0}
local notation "h" => hnFiltration ν z
local notation "L" s:max => localParabolicDegree s (t • LimitBundleFiltration.fibre (h) s) Ω

/-- The error is nonnegative off the old marks. It is summable
on the whole line for every competitor of finite degree. -/
theorem response_pairing (finite : Ω.HasFiniteDegree) (le : t * Nat.card I ≤ 1+t) :
    Summable (fun s => L s - t * ⟪Ω,h⟫) ∧
    Tendsto (fun s => L s) cofinite (𝓝 (t * ⟪Ω,h⟫)) := by
  let B := (Set.range ν)ᶜ
  have hit (s : B) : t * ‖h‖^2 ≤ localParabolicDegree s.val (t • (h).fibre s.val) (h) :=
    adelic_full_contact z s.property le
  have sum : Summable (fun s => L s - t * ⟪Ω,h⟫) := by
    refine (summable_subtype_and_compl (s := B)).mp ⟨?_,?_⟩
    · refine summable_of_sum_le (fun s => sub_nonneg.mpr
        (pairing_le_local Ω (norm_fibre ..) (hit s)))
        (c := ⟪h,Ω⟫ - parabolicDegree ν z Ω) (fun S => ?_)
      let μ : S ↪ OnePoint F :=
        (Function.Embedding.subtype (· ∈ S)).trans (Function.Embedding.subtype (· ∈ B))
      have off (i) (j : S) : ν i ≠ μ j := fun eq => j.val.property ⟨i,eq⟩
      have bound := sum_contact_excess (z := z) (w := fun _ => t)
        off (fun j => hit j.val) finite
      rw [CatZeroCone.inner_comm Ω (h),← Finset.sum_coe_sort S
        (fun s => L s.val - t * ⟪h,Ω⟫)]
      exact bound
    have small : Bᶜ.Finite := by simpa [B] using Set.finite_range ν
    exact small.summable (fun s => L s - t * ⟪Ω,h⟫)
  exact ⟨sum,by simpa using sum.tendsto_cofinite_zero.add_const (t * ⟪Ω,h⟫)⟩

end

/-- Only the filtration on the right needs finite degree. The
left side admits the one-sided estimate by full contact alone. -/
theorem response_comparison (finite : Ψ.HasFiniteDegree)
    (often : ∃ᶠ s in cofinite, ∀ u : A, localParabolicDegree s u Ω ≤ localParabolicDegree s u Ψ)
    {H : LimitBundleFiltration A} (member : H ∈ hnClosure A) : ⟪Ω,H⟫ ≤ ⟪Ψ,H⟫ := by
  refine closure_minimal ?_ (isClosed_le (f := fun x => ⟪Ω,x⟫)
    (g := fun x => ⟪Ψ,x⟫) (by fun_prop) (by fun_prop)) member
  rintro _ ⟨J,fin,μ,x,c,rfl⟩
  let t := (Nat.card J + 1 : ℝ≥0)⁻¹
  have pos : 0 < (t : ℝ) := by unfold t; positivity
  have le : t * Nat.card J ≤ 1+t :=
    le_add_right (inv_mul_le_one_of_le₀ le_self_add zero_le)
  have lim := (response_pairing μ x finite le).2
  change ⟪Ω,c • hnFiltration μ x⟫ ≤ ⟪Ψ,c • hnFiltration μ x⟫
  rw [CatZeroCone.inner_smul_right,CatZeroCone.inner_smul_right]
  refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ pos) c.coe_nonneg
  refine le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds lim ?_
  refine (often.and_eventually (Set.finite_range μ).eventually_cofinite_notMem).mono
    fun s pair => ?_
  exact (pairing_le_local Ω (norm_fibre ..) (adelic_full_contact x pair.2 le)).trans (pair.1 _)

end JetGeometry
