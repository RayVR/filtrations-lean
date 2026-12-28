import ReducedSamples

/-!
# The global metric survives generic reduction

Two reduced filtrations can be compared even if their original
mark sets differ. Evaluate at an infinite sequence of unused
points. The distance of the two fibres has two limits, the
arithmetic distance and the distance in the ultralimit of the
bundle cones. The limits must agree.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration CatZeroCone CatZeroCone.Ultralimit
open RankModule Filter Topology FiltrationCone
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F I L : Type} [Field F] [NumberField F] [Fintype I] [Fintype L]
  {A : FiltrationCone F} {ν : I ↪ OnePoint F} {a : I → OnePoint (𝓞 F)}
  {ρ : ∀ q : Stage F, I ↪ OnePoint 𝔽̄_[q.2.p]} {x : I → A} {z : I → A.FiltrationsModP}
  {μ : L ↪ OnePoint F} {b : L → OnePoint (𝓞 F)}
  {σ : ∀ q : Stage F, L ↪ OnePoint 𝔽̄_[q.2.p]} {y : L → A} {w : L → A.FiltrationsModP}

variable (marks : ∀ i, ν i = (a i).map (algebraMap _ F))
  (marks' : ∀ i, μ i = (b i).map (algebraMap _ F))
  (nodes : ∀ᶠ q in stageUltrafilter F, ∀ i, ρ q i = (a i).map q.2.toResidue)
  (nodes' : ∀ᶠ q in stageUltrafilter F, ∀ i, σ q i = (b i).map q.2.toResidue)
  (rep : ∀ i, Represents (z i) (A.reduce (x i))) (rep' : ∀ i, Represents (w i) (A.reduce (y i)))

include marks marks' nodes nodes' rep rep'
local notation "D" => dist (hnReduction A ρ z) (hnReduction A σ w)
local notation "d" s:max => dist (LimitBundleFiltration.fibre (hnFiltration ν x) (s : F))
  (LimitBundleFiltration.fibre (hnFiltration μ y) (s : F))

/-- Whole filtrations have the same distance before and after
reduction. The two choices of representatives are independent. -/
theorem reduction_distance : D = dist (hnFiltration ν x) (hnFiltration μ y) := by
  let p := fun s : 𝓞 F => ((s : F) : OnePoint F)
  have inj : p.Injective := OnePoint.coe_injective.comp RingOfIntegers.coe_injective
  have off := inj.tendsto_cofinite.eventually
    ((Set.finite_range ν).eventually_cofinite_notMem.and
      (Set.finite_range μ).eventually_cofinite_notMem)
  obtain ⟨s,avoid⟩ := Filter.Eventually.exists_embedding off
  let n := Nat.card I + Nat.card L + 1
  let t := (n : ℝ≥0)⁻¹
  have pos : 0 < t := by unfold t n; positivity
  have scale (r : ℕ) (le : r ≤ n) : t * r ≤ 1 + t :=
    le_add_right (inv_mul_le_one_of_le₀ (by exact_mod_cast le) zero_le)
  have sum : Summable (fun j : ℕ => D - d (s j)) := by
    have nonneg : 0 ≤ (fun j : ℕ => D - d (s j)) := fun j =>
      sub_nonneg.mpr (reduced_distance_lower marks marks' nodes nodes' rep rep'
        (avoid j).1 (avoid j).2)
    refine summable_of_sum_le nonneg (c := ((∑ i, ‖A.reduce (x i)‖) +
      ∑ i, ‖A.reduce (y i)‖) / t) (fun S => ?_)
    rw [le_div_iff₀' (by exact_mod_cast pos : 0 < (t : ℝ)),
      ← Finset.sum_coe_sort S (fun j => D - d (s j))]
    exact reduced_distance_sum marks marks' nodes nodes' rep rep'
      ((Function.Embedding.subtype (· ∈ S)).trans s)
      (fun j => (avoid j.val).1) (fun j => (avoid j.val).2)
      (scale _ (by unfold n; omega)) (scale _ (by unfold n; omega))
  have finiteLimit : Tendsto (fun j => d (s j)) cofinite (𝓝 D) := by
    simpa using sum.tendsto_cofinite_zero.const_sub D
  have escapes := inj.tendsto_cofinite.comp s.injective.tendsto_cofinite
  exact tendsto_nhds_unique finiteLimit ((adelic_fibre_distance ν μ x y).2.comp escapes)

/-- In particular all pairings are preserved, including those
of arbitrary nonnegative multiples of the two filtrations. -/
theorem reduction_inner (c r : ℝ≥0) :
    ⟪c • hnReduction A ρ z,r • hnReduction A σ w⟫ =
      ⟪c • hnFiltration ν x,r • hnFiltration μ y⟫ := by
  rw [CatZeroCone.inner_smul_left,CatZeroCone.inner_smul_left,
    CatZeroCone.inner_smul_right,CatZeroCone.inner_smul_right,
    CatZeroCone.inner_def,CatZeroCone.inner_def,
    reduced_norm marks nodes rep,reduced_norm marks' nodes' rep',
    reduction_distance marks marks' nodes nodes' rep rep']

end JetGeometry
