import PasteDegree
import FlagProduct
import BundleProjection

/-!
# Division of a degree bound between the two parts

For each fixed cutoff, divide the degree of a representative
between the two ranges. First take a limit in the index of the
representative. Then let the cutoff tend to infinity. Compactness
keeps the two bounds within the original budget.
-/

noncomputable section
open ParabolicBundle RankModule BundleFiltration LimitBundleFiltration WeightCone
  CatZeroCone CatZeroCone.Ultralimit Filter Topology
open scoped NNReal

namespace JetGeometry
variable {K : Type} [Field K] [Infinite K] {M : RankModule K}
  {X : Type*} [CatZeroCone X] [WeightCone K M X]
  {Ω Ψ : LimitBundleFiltration X} {D E : ℝ}

private theorem fixed_cut (h : Ω.DegreeLE D) (R : ℝ≥0) :
    ∃ a : ℝ, DegreeLE (X := X) (Ω.truncate R) a ∧
      DegreeLE (X := X) (0 ⊓ Ω.shift R ⊔ Ω.shift (-R)) (D-a) := by
  obtain ⟨x,b,hx,lim,cost⟩ := h
  let f k := BundleFiltration.quotientDegree ((x k).truncate R) / scale X k
  have up (k : ℕ) : f k ≤ b k := (div_le_div_of_nonneg_right
    (cut_degree (cost k).1 R) (scale X k).coe_nonneg).trans (cost k).2
  have bd : ∀ᶠ k in hyperfilter ℕ, ‖f k‖ ≤ D + 1 := by
    filter_upwards [lim.eventually_le_const (lt_add_one D)] with k hk
    have pos : 0 ≤ f k := div_nonneg (quotientDegree_nonneg _) (scale X k).coe_nonneg
    rw [Real.norm_eq_abs,abs_of_nonneg pos]
    exact (up k).trans hk
  have t := (hyperfilter ℕ).tendsto_limUnder_of_norm_le bd
  refine ⟨_,⟨_,f,hx.truncate R,t,fun k => ⟨cut_steps (cost k).1 _,le_rfl⟩⟩,
    ⟨_,_,(Represents.zero.inf (hx.shift R)).sup (hx.shift (-R)),lim.sub t,fun k =>
      ⟨outside_steps (cost k).1 R,?_⟩⟩⟩
  rw [le_sub_iff_add_le',← add_div,degree_layers (cost k).1 R]
  exact (cost k).2

theorem parts_degree_bound (h : Ω.DegreeLE D) :
    ∃ a : ℝ, DegreeLE (X := X) (boundedPart Ω) a ∧
      DegreeLE (X := X) (singularPart Ω) (D - a) := by
  choose a lo hi using fun n : ℕ => fixed_cut h n
  have bd : ∀ᶠ n in hyperfilter ℕ, ‖a n‖ ≤ D := by
    exact Eventually.of_forall fun n => by
      rw [Real.norm_eq_abs,abs_of_nonneg (lo n).nonneg]
      exact sub_nonneg.mp (hi n).nonneg
  have t := (hyperfilter ℕ).tendsto_limUnder_of_norm_le bd
  refine ⟨_,(isClosed_degreeLE X).mem_of_tendsto
    (((tendsto_boundedPart Ω).mono_left Nat.hyperfilter_le_atTop).prodMk_nhds t)
    (Eventually.of_forall lo),?_⟩
  exact (isClosed_degreeLE X).mem_of_tendsto
    (((tendsto_singularPart Ω).mono_left Nat.hyperfilter_le_atTop).prodMk_nhds
      ((tendsto_const_nhds (x := D)).sub t))
    (Eventually.of_forall fun n => by simpa only [NNReal.coe_natCast] using! hi n)

end JetGeometry
