import BlockPair
import QuotientTable

/-!
# The pairing of two finite quotients

The cone sum satisfies the modular identity. The pairing
is the logarithm of the index of the sum of the two
subgroups. The measurements also hold when only the
lengths and the steps at zero are retained.
-/

noncomputable section
open Discrete Discrete.PartitionProfile Function Set Filter
  RankModule RealFiltration CatZeroCone MetricLattice
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Observations
variable {Λ : Type} [AddCommGroup Λ]
  {H J N : AddSubgroup Λ} {u : SampleSpace → Λ}

variable {K : Type} [Field K]
open Gaussian Gaussian.RankFamily
variable {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ}
  (lim : (smallScaleFilter K).IsGeneralizedLimit μ)
  (sym : ∀ c : UnitPair, ∀ f, (smallScaleFilter K).BoundedAtFilter f →
    μ (f ∘ RankFamily.rotate c) = μ f)
local notation "W" => GaussianLogVolume.model (gaussianMeanSlope lim sym)
variable {p : AddSubgroup Λ → PartitionProfile} (hp : Compatible p)
local notation "U(" H ")" => GaussianModel.filtration (W) (p (H))
include hp

theorem size (H : AddSubgroup Λ) [H.FiniteIndex] :
    ‖U(H)‖ ^ 2 = Real.log H.index := by
  obtain ⟨u,h,e⟩ := hp.1 H inferInstance
  rw [e,AddSubgroup.index_eq_card]
  exact point_norm lim sym h

theorem modular (H J : AddSubgroup Λ) [H.FiniteIndex] [J.FiniteIndex] :
    U(H) ∔ U(J) = U(H ⊔ J) ∔ U(H ⊓ J) := by
  obtain ⟨g,I,T,l,r,c,w⟩ := hp.2 H J inferInstance inferInstance
  rw [l,r,c,w]
  change frame lim sym g (axis I) ∔ frame lim sym g (axis T) =
    frame lim sym g (axis (I ∩ T)) ∔ frame lim sym g (axis (I ∪ T))
  rw [← frame_add,← frame_add,axis_sum]

theorem index_pairing (H J : AddSubgroup Λ) [H.FiniteIndex] [J.FiniteIndex] :
    ⟪U(H),U(J)⟫ = Real.log (H ⊔ J).index := by
  obtain ⟨g,I,T,l,r,c,_⟩ := hp.2 H J inferInstance inferInstance
  have _ : (H ⊔ J).FiniteIndex := AddSubgroup.finiteIndex_of_le (H := H) le_sup_left
  rw [l,r,← size lim sym hp (H ⊔ J),c]
  exact (overlap lim sym g I T).trans
    ((Edge.model_variance g (axis (I ∩ T)) lim sym).trans (axis_val _)).symm

theorem index_pos_norm (H : AddSubgroup Λ) [H.FiniteIndex] (h : 1 < H.index) : 0 < ‖U(H)‖ := by
  have pos : 0 < ‖U(H)‖ ^ 2 := by
    rw [size lim sym hp]
    exact Real.log_pos (Nat.one_lt_cast.mpr h)
  nlinarith [norm_nonneg U(H)]

theorem index_half (H : AddSubgroup Λ) [H.FiniteIndex] (h : 1 < H.index) :
    dim ((U(H)).step 0) = 1 / 2 := by
  obtain ⟨g,I,_,l,_⟩ := hp.2 H H inferInstance inferInstance
  have pos := index_pos_norm lim sym hp H h
  rw [l] at pos ⊢
  exact Angles.half_step (frame lim sym g) (frame_tail lim sym g) (x := axis I) pos

theorem index_angle (H J : AddSubgroup Λ) [H.FiniteIndex] [J.FiniteIndex]
    (h : 1 < H.index) (j : 1 < J.index) :
    Real.log (H ⊔ J).index =
      √(Real.log H.index) * √(Real.log J.index) *
        Real.cos (Real.pi * dist ((U(H)).step 0) ((U(J)).step 0)) := by
  have hx := index_pos_norm lim sym hp H h
  have hy := index_pos_norm lim sym hp J j
  obtain ⟨g,I,T,l,r,_⟩ := hp.2 H J inferInstance inferInstance
  rw [← index_pairing lim sym hp,← size lim sym hp H,← size lim sym hp J,
    Real.sqrt_sq hx.le,Real.sqrt_sq hy.le]
  rw [l] at hx ⊢
  rw [r] at hy ⊢
  exact block_angle lim sym g I T hx hy

end HeightGeometry.Observations
