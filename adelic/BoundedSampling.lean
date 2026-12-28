import MovingTests
import SampleRate

/-!
# Failure at a bounded number of points per unit of scale

Start with one fixed filtration of finite degree. Its constant
sequence has normalized degree zero. Reparametrization keeps
all prescribed values, and its cost is at most twice the
limiting sample density times the original unscaled degree.
-/

noncomputable section
open NumberField ParabolicBundle RankModule LimitBundleFiltration WeightCone
  BundleFiltration CatZeroCone CatZeroCone.Ultralimit Filter Topology OnePoint
open scoped NNReal
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {T : ℕ → Finset (OnePoint F)} {c : ℝ}

/-- The linear cost of retaining all fixed points and the digits
of a binary sequence vanishes after division by the scale. -/
private theorem reparametrization_bound
    (rate : Tendsto (fun n => ((T n).card:ℝ) / n.factorial) (hyperfilter ℕ) (𝓝 c))
    {y : ℕ → BundleFiltration A.M} {Ψ : LimitBundleFiltration A}
    (rep : Represents y Ψ) {d : ℝ} (pos : 0 ≤ d)
    (bound : ∀ n, (y n).HasFiniteDegreeSteps ∧
      (y n).quotientDegree ≤ (2 * (T n).card + 3 * n + 5 : ℝ) * d) :
    Ψ.DegreeLE (2 * c * d) := by
  let b := fun n => (2 * (((T n).card:ℝ) / n.factorial) +
    8 * ((2:ℝ)^n / n.factorial)) * d
  have negligible := (FloorSemiring.tendsto_pow_div_factorial_atTop (2:ℝ)).mono_left
    Nat.hyperfilter_le_atTop
  have lim : Tendsto b (hyperfilter ℕ) (𝓝 (2 * c * d)) := by
    simpa only [b,mul_zero,add_zero] using
      ((rate.const_mul 2).add (negligible.const_mul 8)).mul_const d
  refine ⟨y,b,rep,lim,fun n => ⟨(bound n).1,?_⟩⟩
  have small : 3 * (n:ℝ) + 5 ≤ 8 * 2^n := by
    have h : n < 2^n := Nat.lt_two_pow_self
    exact_mod_cast (show 3*n + 5 ≤ 8 * 2^n by omega)
  change (y n).quotientDegree / (((n.factorial : ℕ) : ℝ≥0) : ℝ) ≤ b n
  unfold b
  rw [NNReal.coe_natCast,← mul_div_assoc,← mul_div_assoc,← add_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((bound n).2.trans
    (mul_le_mul_of_nonneg_right (by linarith only [small]) pos)) (by positivity)

/-- A bounded sample density permits a separated family of
finite degree. All values on the prescribed sets, all fixed
fibres and all fixed local degrees agree with a common object
of degree zero. Both sides are approximable by truncations. -/
theorem bounded_density_family (A : FiltrationCone F)
    (rate : Tendsto (fun n => ((T n).card:ℝ) / n.factorial) (hyperfilter ℕ) (𝓝 c)) :
    ∃ (d r : ℝ) (Ω : LimitBundleFiltration A) (Y : (ℕ → Bool) → LimitBundleFiltration A),
      0 < r ∧ Ω.DegreeLE 0 ∧ Tendsto (fun k : ℕ => Ω.truncate k) atTop (𝓝 Ω) ∧
      (∀ a, (Y a).DegreeLE (2*c*d) ∧
        Tendsto (fun k : ℕ => (Y a).truncate k) atTop (𝓝 (Y a)) ∧
        (∀ t, Ω.fibre t = (Y a).fibre t ∧
          ∀ z : A, localParabolicDegree t z Ω = localParabolicDegree t z (Y a)) ∧
        ∀ s : ℕ → OnePoint F, (∀ᶠ n in hyperfilter ℕ, s n ∈ T n) →
          movingFibre s Ω = movingFibre s (Y a)) ∧
      ∀ a b, a ≠ b → r ≤ dist (Y a) (Y b) := by
  obtain ⟨ξ,finite,pos⟩ := step_with_two_values A
  let Ω : LimitBundleFiltration A := ofConst (hyperfilter ℕ) ξ
  have base : Represents (fun _ => ξ) Ω := Represents.const _
  have zero : Ω.DegreeLE 0 := by
    refine ⟨_,fun n => ξ.quotientDegree / n.factorial,base,?_,fun n => ⟨finite,?_⟩⟩
    · exact ((tendsto_const_div_atTop_nhds_zero_nat ξ.quotientDegree).comp
        factorial_tendsto_atTop).mono_left Nat.hyperfilter_le_atTop
    · change ξ.quotientDegree / (((n.factorial : ℕ) : ℝ≥0) : ℝ) ≤ _
      rw [NNReal.coe_natCast]
  have tail : Tendsto (fun k : ℕ => Ω.truncate k) atTop (𝓝 Ω) := by
    refine ((isConeEmbedding_ofConst (𝒰 := hyperfilter ℕ)).isometry.continuous
      |>.continuousAt |>.tendsto |>.comp ξ.tendsto_truncate).congr fun k => ?_
    exact (base.truncate k).ofFamily_eq
  have two : 0 < dist (Ω.fibre (0 : F)) (Ω.fibre ∞) := by
    rw [fibre_eq_limitFibre,fibre_eq_limitFibre]
    have low := MetricLatticeHom.represents_mapUltralimit (Subbundle.fibre (0 : F)) base
    have high := MetricLatticeHom.represents_mapUltralimit (Subbundle.fibre ∞) base
    exact pos.trans_eq (tendsto_nhds_unique tendsto_const_nhds (low.tendsto_dist high))
  obtain ⟨Y,eq,keep,cost,far⟩ := moving_tests (A := A) base (p := (0:F)) (q := ∞) (by simp) T
  refine ⟨ξ.quotientDegree,_,Ω,Y,two,zero,tail,fun a => ?_,far⟩
  obtain ⟨y,rep,h⟩ := cost a
  refine ⟨reparametrization_bound rate rep (quotientDegree_nonneg ξ) (fun n => h n finite),
    ?_,fun t => ⟨(eq a t).1.symm,fun z => ((eq a t).2 z).symm⟩,fun s mem => (keep a s mem).symm⟩
  have same : movingFibre (fun _ => ∞) (Y a) = movingFibre (fun _ => ∞) Ω := by
    rw [moving_constant,moving_constant,(eq a ∞).1]
  refine Metric.tendsto_nhds.mpr fun ε ep => ?_
  filter_upwards [Metric.tendsto_nhds.mp tail ε ep] with n hn
  rw [dist_comm,moving_tail (Y a) (fun _ => ∞),same,← moving_tail Ω (fun _ => ∞),dist_comm]
  exact hn

end JetGeometry
