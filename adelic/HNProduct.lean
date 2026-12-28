import HNProjection
import FlagProduct

/-!
# The two coordinate laws for marked filtrations

A common shift of each weight gives a single shift of the global
filtration. Order and this shift formula show that the singular
part of the output depends only on the singular parts of the inputs.
-/

noncomputable section
open ParabolicBundle RankModule LimitBundleFiltration WeightCone
  CatZeroCone CatZeroCone.Ultralimit Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry

variable {K : Type} [Field K] [Infinite K] {M : RankModule K}
  {I : Type} [Fintype I] (ν : I ↪ OnePoint K)
local notation "W" => Ultrapower M.Filtration
local notation "C(" a ")" => ofConst (hyperfilter ℕ)
  (RealFiltration.const (L := M.Sub Unit) a)

private theorem constant_image (c : ℝ) :
    const C(c) = ofConst (hyperfilter ℕ) (RealFiltration.const c) :=
  ((Subbundle.const M).represents_mapUltralimit (Represents.const _)).unique
    (.const _) fun _ => RealFiltration.map_const _ _

private theorem common_slope (z : I → W) (c : ℝ) :
    ⟪hnFiltration ν z,const C(c)⟫ = ∑ i, ⟪z i,C(c)⟫ := by
  rw [constant_image,CatZeroCone.inner_comm,inner_constant,hn_mean,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [CatZeroCone.inner_comm,inner_constant]

theorem hn_shift (z : I → W) (c : ℝ) :
    hnFiltration ν (fun i => (z i).shift c) =
      (hnFiltration ν z).shift (Fintype.card I * c) := by
  have e := eq_coneAdd_sum_smul (a := fun _ : I => (1:ℝ≥0))
    (norm_eq := norm_const C(c)) (dist_le := dist_hnFiltration_le ν
      (fun i => z i ∔ (1 : ℝ≥0) • C(c)) z)
    (before := (common_slope ν z c).le) (after := sum_inner_le_inner_hnFiltration ν _ C(c))
  have a (t : ℝ≥0) : t • const C(c) =
      ofConst (hyperfilter ℕ) (RealFiltration.const (t * c)) := by
    rw [constant_image]
    exact ((Represents.const _).smul t).unique (.const _) fun _ => RealFiltration.smul_const _ _
  rw [a] at e
  simpa [Ultralimit.shift] using e

/-- The law holds even if some inputs lose all their norm at
every bounded truncation. -/
theorem singularPart_hn (z : I → W) :
    singularPart (hnFiltration ν z) = hnFiltration ν (fun i => singularPart (z i)) := by
  choose y lim b using fun i => singularPart_approximation (z i)
  have zero : boundedPart (hnFiltration ν (fun i => singularPart (z i))) = 0 := by
    rw [boundedPart_hn]
    simp only [boundedPart_singularPart]
    apply CatZeroCone.norm_eq_zero.mp
    exact le_antisymm ((norm_hnFiltration_le ν _).trans (by simp)) (CatZeroCone.norm_nonneg _)
  have moving : Tendsto (fun k i => y i k) atTop (𝓝 (fun i => singularPart (z i))) :=
    tendsto_pi_nhds.mpr lim
  have t := (continuous_hnFiltration ν (X := W)).tendsto (fun i => singularPart (z i)) |>.comp
    moving
  have u := (continuous_singularPart.tendsto _).comp t
  rw [singularPart_eq_self zero] at u
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds u
    (Eventually.of_forall fun k => ?_)
  have l := hn_mono ν (fun i => (b i k).1)
  have h := hn_mono ν (fun i => (b i k).2)
  rw [hn_shift] at l h
  exact (singularPart_shift_bounds l h).symm

theorem hn_product (z : I → W) :
    hnFiltration ν z = hnFiltration ν (fun i => boundedPart (z i)) ∔
      hnFiltration ν (fun i => singularPart (z i)) := by
  simpa only [boundedPart_hn,singularPart_hn] using parts_sum (hnFiltration ν z)

end JetGeometry
