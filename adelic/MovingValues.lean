import ExhaustingPoles

/-!
# Fixed and moving evaluations of a bundle filtration

Start with one finite filtration whose values at zero and
infinity differ. A pullback of degree at most n + 2 costs
vanishing degree at scale n!. Fixed points eventually have
one common value. A pair of adjacent points still separates
the new filtration from its translate.
-/

noncomputable section
open NumberField ParabolicBundle RankModule BundleFiltration LimitBundleFiltration
open CatZeroCone CatZeroCone.Ultralimit MetricLatticeHom Filter Topology OnePoint
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F]

/-- The degree-one pencil supplies a single filtration of finite
degree with distinct values at zero and infinity. -/
theorem step_with_two_values (A : FiltrationCone F) :
    ∃ ξ : BundleFiltration A.M, ξ.HasFiniteDegreeSteps ∧
      0 < dist (ξ.map (Subbundle.fibre (0 : F))) (ξ.map (Subbundle.fibre ∞)) := by
  obtain ⟨Ω,_,finite,_,size,orth,_⟩ := orthogonal_curve A one_pos
  have pos : 0 < dist (Ω.fibre (0 : F)) (Ω.fibre ∞) := by
    apply dist_pos.mpr
    intro eq
    have zero := orth (0 : F) ∞ (by simp)
    rw [eq,inner_self,norm_fibre,size] at zero
    exact (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne' zero
  rw [fibre_eq_limitFibre,fibre_eq_limitFibre] at pos
  obtain ⟨ξ,D,rep,_,bound⟩ := finite.degreeLE
  have lim := (represents_mapUltralimit (Subbundle.fibre (0 : F)) rep).tendsto_dist
    (represents_mapUltralimit (Subbundle.fibre ∞) rep)
  obtain ⟨n,hn⟩ := (lim.eventually_const_lt pos).exists
  exact ⟨ξ n,(bound n).1,hn⟩

omit [NumberField F] in
/-- Evaluation commutes with a pullback before passage to the limit. -/
theorem step_value {M : RankModule F} [Infinite F] (ξ : BundleFiltration M)
    (φ : RationalMap F) (s : OnePoint F) :
    (ξ.map (Subbundle.pullback φ)).map (Subbundle.fibre s) =
      ξ.map (Subbundle.fibre (φ s)) :=
  RealFiltration.ext fun _ => Subbundle.fibre_pullback φ

/-- A bound linear in n becomes zero at the factorial scale. -/
private theorem slow_degree {A : FiltrationCone F} {Ω : LimitBundleFiltration A}
    {y : ℕ → BundleFiltration A.M} (rep : Represents y Ω)
    (finite : ∀ n, (y n).HasFiniteDegreeSteps) {d : ℝ} (pos : 0 ≤ d)
    (bound : ∀ n, (y n).quotientDegree ≤ (n+2:ℝ) * d) : Ω.DegreeLE 0 := by
  let D := fun n : ℕ => (2:ℝ) ^ n / n.factorial * (2*d)
  have lim : Tendsto D (hyperfilter ℕ) (𝓝 0) := by
    simpa [D] using ((FloorSemiring.tendsto_pow_div_factorial_atTop (2:ℝ)).mul_const
      (2*d)).mono_left Nat.hyperfilter_le_atTop
  refine ⟨y,D,rep,lim,fun n => ⟨finite n,?_⟩⟩
  change (y n).quotientDegree / (((n.factorial : ℕ) : ℝ≥0) : ℝ) ≤ D n
  have small : (n:ℝ) + 2 ≤ 2^n * 2 := by
    have h : n < 2^n := Nat.lt_two_pow_self
    exact_mod_cast (show n + 2 ≤ 2^n * 2 by omega)
  unfold D
  rw [NNReal.coe_natCast,div_mul_eq_mul_div,← mul_assoc]
  exact div_le_div_of_nonneg_right ((bound n).trans
    (mul_le_mul_of_nonneg_right small pos)) (by positivity)

/-- All ordinary fibres can be equal in degree zero, even when
a fixed translation moves the limit by a positive distance. -/
theorem degree_zero_motion (A : FiltrationCone F) :
    ∃ (Ω : LimitBundleFiltration A) (z : A), Ω.DegreeLE 0 ∧ (∀ p, Ω.fibre p = z) ∧
      0 < dist Ω (Ω.pullback (affineLine 1 1 one_ne_zero)) := by
  obtain ⟨ξ,finite,pos⟩ := step_with_two_values A
  obtain ⟨f,g,x,cost,fixed,low,high⟩ := exhausting_poles F
  let y (n) := (ξ.map (Subbundle.pullback (f n))).map (Subbundle.pullback (g n))
  let Ω : LimitBundleFiltration A := ofFamily (hyperfilter ℕ) y
  have rep : Represents y Ω :=
    ⟨isBoundedUnder_of_eventually_le (a := ‖ξ‖) (Eventually.of_forall fun n => by
      simp [y,RealFiltration.norm_map]),rfl⟩
  have eval (n) (p : OnePoint F) :
      (y n).map (Subbundle.fibre p) = ξ.map (Subbundle.fibre (f n (g n p))) := by
    unfold y
    rw [step_value,step_value]
  let z := ξ.map (Subbundle.fibre ∞)
  refine ⟨Ω,ofConst (hyperfilter ℕ) z,?_,fun p => ?_,?_⟩
  · refine slow_degree rep (fun n => (finite.pullback _).pullback _)
      (quotientDegree_nonneg ξ) (fun n => ?_)
    have le := finite.quotientDegree_pullback_le (f n)
    rw [(cost n).1,Nat.cast_one,one_mul] at le
    exact ((finite.pullback _).quotientDegree_pullback_le (g n)).trans
      (mul_le_mul (by exact_mod_cast (cost n).2) le (quotientDegree_nonneg _) (by positivity))
  · rw [fibre_eq_limitFibre]
    have same : Represents (fun _ => z) (Ω.limitFibre p) := by
      refine (represents_mapUltralimit (Subbundle.fibre p) rep).congr ?_
      filter_upwards [Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop (fixed p)] with n hn
      rw [eval,hn]
    exact same.ofFamily_eq.symm
  let τ := affineLine (1:F) 1 one_ne_zero
  have lim := rep.tendsto_dist (represents_mapUltralimit (Subbundle.pullback τ) rep)
  refine pos.trans_le (ge_of_tendsto' lim fun n => ?_)
  have le := RealFiltration.dist_map_le (Subbundle.fibre (x n)) (y n)
    ((y n).map (Subbundle.pullback τ))
  rw [eval,low,step_value,eval,show τ (x n) = ((x n + 1 : F) : OnePoint F) by
    simp [τ],high] at le
  exact le

end JetGeometry
