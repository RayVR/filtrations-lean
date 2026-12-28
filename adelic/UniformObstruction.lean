import RankDistortion

/-!
# No uniform embedding of normalized rank families in L¹

A translation by the identity always has squared length two.
Every translation by a rank one matrix has squared length 2/n.
Uniform continuity and a uniform inverse contradict the bound
on the average scalar differences.
-/

noncomputable section
open Matrix MeasureTheory
namespace HeightGeometry.CutMetric

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Type*} [MetricSpace X]

theorem distance_formula (f g : Lp ℝ 1 μ) :
    Integrable (fun a => |f a - g a|) μ ∧ dist f g = ∫ a, |f a - g a| ∂μ := by
  have h := (memLp_one_iff_integrable.mp (Lp.memLp f)).sub
    (memLp_one_iff_integrable.mp (Lp.memLp g))
  refine ⟨h.abs,?_⟩
  rw [Lp.dist_def,eLpNorm_one_eq_lintegral_eNorm h.aestronglyMeasurable]
  simpa only [Real.norm_eq_abs,Pi.sub_apply] using
    (integral_norm_eq_lintegral_eNorm h.aestronglyMeasurable).symm

local notation "K" => (ZMod 2)
local notation "B(" n ")" => (Matrix (Fin n) (Fin n) K)

theorem no_uniform_embedding
    (models : ∀ n : ℕ, 0 < n → ∃ p : B(n) → X, ∀ A B,
      dist (p A) (p B) ^ 2 = 2 * ((A-B).rank : ℝ) / n)
    (f : X → Lp ℝ 1 μ) : ¬ IsUniformEmbedding f := by
  intro h
  obtain ⟨_,cont,back⟩ := Metric.isUniformEmbedding_iff.mp h
  obtain ⟨ε,ep,sep⟩ := back 1 one_pos
  obtain ⟨δ,dp,near⟩ := Metric.uniformContinuous_iff.mp cont (ε/8) (by positivity)
  obtain ⟨n,big⟩ := exists_nat_gt (2 / δ^2)
  have np : (0:ℝ) < n := lt_trans (by positivity) big
  obtain ⟨p,e⟩ := models n (by exact_mod_cast np)
  let s := fun a => f (p a)
  have far (x : B(n)) : ε ≤ dist (s (x+1)) (s x) := by
    by_contra! lt
    have z : dist (p (x+1)) (p x) < 1 := sep lt
    have u := e (x+1) x
    rw [add_sub_cancel_left,Matrix.rank_one,Fintype.card_fin,mul_div_cancel_right₀ _ np.ne'] at u
    nlinarith only [z,u,dist_nonneg (x := p (x+1)) (y := p x)]
  have short (u v : Fin n → K) (x : B(n)) :
      dist (s (x + vecMulVec u v)) (s x) ≤ ε/8 := by
    apply le_of_lt
    apply near
    apply lt_of_pow_lt_pow_left₀ 2 dp.le
    rw [e,add_sub_cancel_left,div_lt_iff₀ np]
    have r : ((vecMulVec u v).rank : ℝ) ≤ 1 := by exact_mod_cast rank_vecMulVec_le u v
    nlinarith only [r,(div_lt_iff₀ (sq_pos_of_pos dp)).mp big]
  have b := score_bound (μ := μ) vecMulVec (1:B(n))
    Matrix.add_vecMulVec Matrix.vecMulVec_add generate_identity exponent_two
    (fun x a => s x a) (fun x y => (distance_formula _ _).1)
    (fun x => (far x).trans_eq (distance_formula _ _).2)
    (fun u v x => (distance_formula _ _).2.symm.trans_le (short u v x))
  linarith only [b,ep]

end HeightGeometry.CutMetric
