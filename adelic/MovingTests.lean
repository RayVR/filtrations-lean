import MovingInterpolation
import MovingEvaluation
import LocalPullback
import MovingValues

/-!
# Invariance at fixed points and separation at moving points

At each stage conjugate an interpolating polynomial by a
projective transformation. All local degrees at a simple
fixed point are unchanged, even for weights that vary with
the stage. The remaining points can certify separation.
-/

noncomputable section
open NumberField ParabolicBundle RankModule BundleFiltration LimitBundleFiltration WeightCone
open CatZeroCone CatZeroCone.Ultralimit MetricLatticeHom Filter Topology OnePoint Matrix
open scoped NNReal MatrixGroups RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω : LimitBundleFiltration A} {p q : OnePoint F}

local notation "g(" γ ")" => RationalMap.mobius γ

private theorem simple_stage {s : OnePoint F} {φ : RationalMap F} {z : A.M.Filtration}
    {R : ℕ} (hz : z.HasIntegerJumps R) (simple : φ.multiplicity s (φ s) = 1)
    (ξ : BundleFiltration A.M) :
    localDegree s z (ξ.map (Subbundle.pullback φ)) = localDegree (φ s) z ξ := by
  simpa using ramified_local_degree hz (m := 1) (by simpa using simple) ξ

private theorem mobius_order (A : FiltrationCone F) (γ : GL (Fin 2) F) (s : OnePoint F) :
    (g(γ)).multiplicity s (g(γ) s) = 1 := by
  obtain ⟨m,pos,le,eq⟩ := finite_order A (mobius_escapes γ) s
  rw [RationalMap.mobius_degree] at le
  rw [eq,show m = 1 by omega,Nat.cast_one]

/-- The identity of local degrees is exact before the ultralimit. -/
theorem conjugate_test (γ : GL (Fin 2) F) (φ : RationalMap F) (s : OnePoint F)
    (fixed : φ (g(γ) s) = g(γ) s) (simple : φ.multiplicity (g(γ) s) (g(γ) s) = 1)
    {z : A.M.Filtration} {R : ℕ} (hz : z.HasIntegerJumps R) (ξ : BundleFiltration A.M) :
    localDegree s z (((ξ.map (Subbundle.pullback (g(γ⁻¹)))).map
      (Subbundle.pullback φ)).map (Subbundle.pullback (g(γ)))) = localDegree s z ξ := by
  classical
  have order : φ.multiplicity (g(γ) s) (φ (g(γ) s)) = 1 := by rwa [fixed]
  rw [simple_stage hz (mobius_order A γ s),simple_stage hz order,fixed,
    simple_stage hz (mobius_order A γ⁻¹ (g(γ) s))]
  simp

/-- All fixed fibres and all their local degrees can have the
same values on a family indexed by infinite binary sequences.
The values can agree on a further finite set at each stage.
Two different sequences force a distance at least that between
the two selected fibres. -/
theorem moving_tests {x : ℕ → BundleFiltration A.M} (base : Represents x Ω)
    (ne : p ≠ q) (T : ℕ → Finset (OnePoint F)) :
    ∃ Y : (ℕ → Bool) → LimitBundleFiltration A,
      (∀ a s, (Y a).fibre s = Ω.fibre s ∧
        ∀ z : A, localParabolicDegree s z (Y a) = localParabolicDegree s z Ω) ∧
      (∀ a (s : ℕ → OnePoint F), (∀ᶠ n in hyperfilter ℕ, s n ∈ T n) →
        movingFibre s (Y a) = movingFibre s Ω) ∧
      (∀ a, ∃ y : ℕ → BundleFiltration A.M, Represents y (Y a) ∧
        ∀ n, (x n).HasFiniteDegreeSteps → (y n).HasFiniteDegreeSteps ∧
          (y n).quotientDegree ≤ (2 * (T n).card + 3 * n + 5 : ℝ) * (x n).quotientDegree) ∧
      ∀ a b, a ≠ b → dist (Ω.fibre p) (Ω.fibre q) ≤ dist (Y a) (Y b) := by
  classical
  obtain ⟨γ,v,f,degs,fixed,keep,moving⟩ := moving_interpolation ne T
  let y : (ℕ → Bool) → ℕ → BundleFiltration A.M := fun a n =>
    (((x n).map (Subbundle.pullback (g((γ n)⁻¹)))).map
    (Subbundle.pullback (f a n))).map (Subbundle.pullback (g(γ n)))
  let Y : (ℕ → Bool) → LimitBundleFiltration A := fun a => ofFamily (hyperfilter ℕ) (y a)
  have rep (a) : Represents (y a) (Y a) := by
    refine ⟨?_,rfl⟩
    simpa only [y,RealFiltration.norm_map] using base.bounded
  have eval (a n s) : (y a n).map (Subbundle.fibre s) =
      (x n).map (Subbundle.fibre (g((γ n)⁻¹) (f a n (g(γ n) s)))) := by
    unfold y
    rw [step_value,step_value,step_value]
  refine ⟨Y,fun a s => ⟨?_,fun z => ?_⟩,fun a s hs => ?_,fun a => ⟨y a,rep a,?_⟩,
    fun a b diff => ?_⟩
  · rw [fibre_eq_limitFibre,fibre_eq_limitFibre]
    have same : Represents (fun n => (x n).map (Subbundle.fibre s)) ((Y a).limitFibre s) := by
      refine (represents_mapUltralimit (Subbundle.fibre s) (rep a)).congr ?_
      filter_upwards [Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop (fixed s)] with n hs
      rw [eval,(hs a).1]
      simp
    exact same.ofFamily_eq.symm.trans
      (represents_mapUltralimit (Subbundle.fibre s) base).ofFamily_eq
  · obtain ⟨w,R,model⟩ := exists_isIntegralApproximation z
    refine tendsto_nhds_unique_of_eventuallyEq
      (tendsto_localDegree_div_scale s model.represents (rep a))
      (tendsto_localDegree_div_scale s model.represents base) ?_
    filter_upwards [Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop (fixed s)] with n hs
    exact congrArg (· / (scale A n : ℝ))
      (conjugate_test (A := A) _ _ s (hs a).1 (hs a).2 (model.hasIntegerJumps n) (x n))
  · have same : Represents (fun n => (x n).map (Subbundle.fibre (s n)))
        (movingFibre s (Y a)) := by
      refine (moving_rep (rep a) s).congr ?_
      filter_upwards [hs] with n hn
      rw [eval,(keep n _ hn a).1]
      simp
    exact same.ofFamily_eq.symm.trans (moving_rep base s).ofFamily_eq
  · intro n hx
    have first := hx.pullback (g((γ n)⁻¹))
    have second := first.pullback (f a n)
    refine ⟨second.pullback _,?_⟩
    have old := hx.quotientDegree_pullback_le (g((γ n)⁻¹))
    have cost := second.quotientDegree_pullback_le (g(γ n))
    rw [RationalMap.mobius_degree,Nat.cast_one,one_mul] at cost old
    exact cost.trans ((first.quotientDegree_pullback_le (f a n)).trans
      (mul_le_mul (by exact_mod_cast degs a n) old (quotientDegree_nonneg _) (by positivity)))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp diff
  rw [fibre_eq_limitFibre,fibre_eq_limitFibre]
  have original := (represents_mapUltralimit (Subbundle.fibre p) base).tendsto_dist
    (represents_mapUltralimit (Subbundle.fibre q) base)
  refine le_of_tendsto_of_tendsto original ((rep a).tendsto_dist (rep b)) ?_
  filter_upwards [Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop (moving a i),
    Filter.Eventually.filter_mono Nat.hyperfilter_le_atTop (moving b i)] with n ha hb
  have le := RealFiltration.dist_map_le (Subbundle.fibre (v n i)) (y a n) (y b n)
  rw [eval,eval,ha,hb] at le
  cases ea : a i <;> cases eb : b i
  · exact (hi (ea.trans eb.symm)).elim
  · simp only [ea,eb,Bool.false_eq_true,ite_false,ite_true,RationalMap.mobius_apply,
      inv_smul_smul] at le
    exact (dist_comm ..).trans_le le
  · simp only [ea,eb,Bool.false_eq_true,ite_false,ite_true,RationalMap.mobius_apply,
      inv_smul_smul] at le
    exact le
  · exact (hi (ea.trans eb.symm)).elim

end JetGeometry
