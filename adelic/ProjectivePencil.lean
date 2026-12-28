import FlagAngles
import ProjectiveContrast

/-!
# Pairwise complements at the same threshold

Over a finite field with q elements the q + 1 projective
directions yield actual subspaces of rank one half. Any two
are complementary. The ambient field may have characteristic
zero. The construction concerns subspaces of a rank module,
not a representation of a projective space by lines over K.
-/

noncomputable section
open Discrete Discrete.PartitionProfile Module RankModule MetricLattice
  RealFiltration CatZeroCone MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Flags

variable {k V K I : Type} [Field k] [AddCommGroup V] [Module k V] [Field K]
  [Fintype k] [Fintype I]
open Gaussian Gaussian.RankFamily
variable {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ}
  (lim : (smallScaleFilter K).IsGeneralizedLimit μ)
  (sym : ∀ c : UnitPair, ∀ f, (smallScaleFilter K).BoundedAtFilter f →
    μ (f ∘ RankFamily.rotate c) = μ f)
local notation "W" => GaussianLogVolume.model (gaussianMeanSlope lim sym)
open ValuedLattice

theorem compl_of_distance {L : Type*} [CompleteMetricLattice L]
    (top : val (⊤ : L) = 1) (bot : val (⊥ : L) = 0)
    {A B : L} (d : dist A B = 1) : IsCompl A B := by
  rw [MetricLattice.dist_eq] at d
  have lo : val (⊥ : L) ≤ val (A ⊓ B) := val_mono bot_le
  have hi : val (A ⊔ B) ≤ val (⊤ : L) := val_mono le_top
  refine ⟨disjoint_iff.mpr (eq_of_le_of_val_le bot_le ?_).symm,
    codisjoint_iff.mpr (eq_of_le_of_val_le le_top ?_)⟩ <;> linarith

theorem pencil (k : Type) [Field k] [Fintype k] :
    ∃ A : Option k → (W).M.Sub Unit,
      (∀ a, dim (A a) = 1/2) ∧ ∀ a b, a ≠ b → IsCompl (A a) (A b) := by
  obtain ⟨e₀,_,_⟩ := basis_lines (show (none : Option k) ≠ some 0 by simp)
  obtain ⟨p,_,norm,add,half,angle,_⟩ := angular_flags lim sym e₀
  have length (a : Option k) : 0 < ‖p (lineFlag a)‖ := by
    obtain ⟨b,h⟩ := exists_ne a
    obtain ⟨e,l,_⟩ := contrasts h.symm
    have pos : 0 < Real.log (Fintype.card k) :=
      Real.log_pos (Nat.one_lt_cast.mpr Fintype.one_lt_card)
    rw [l]
    have sq := norm e contrast
    norm_num [Fin.sum_univ_two,contrast] at sq
    nlinarith [norm_nonneg (p (flag e contrast))]
  refine ⟨fun a => (p (lineFlag a)).step 0,fun a => half _ (length a),?_⟩
  intro a b h
  have op : IsOpposite (p (lineFlag a)) (p (lineFlag b)) := by
    obtain ⟨e,l,r⟩ := contrasts h
    rw [l,r]
    exact isOpposite_map_neg (fun x => p (flag e x)) (add e) contrast
  have eq := norm_coneAdd_sq (p (lineFlag a)) (p (lineFlag b))
  have zero : p (lineFlag a) ∔ p (lineFlag b) = 0 := op
  rw [zero,CatZeroCone.norm_zero] at eq
  have div : ⟪p (lineFlag a),p (lineFlag b)⟫ /
      (‖p (lineFlag a)‖ * ‖p (lineFlag b)‖) = -1 := by
    rw [div_eq_iff (mul_pos (length a) (length b)).ne']
    rw [op.norm_eq] at eq ⊢
    linarith only [eq]
  apply compl_of_distance (Frame.one (W)) ((W).M.valuation_bot Unit)
  rw [angle _ _ (length a) (length b),div,Real.arccos_neg_one,div_self Real.pi_pos.ne']

end HeightGeometry.Flags
