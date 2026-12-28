import CommonProfiles
import JointLimit

/-!
# Reconstruction from separate profiles

For each profile, prescribe its digit point at a separate infinite
sequence of marks. Its required pairing is the inner product with
the total profile. The finite numerical condition then forces the
constant filtration of the total digit point.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration FiltrationCone CatZeroCone
open ModP DigitProfile Discrete Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F I κ : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  [Fintype I] [Fintype κ] {a : I → κ → DigitProfile} {V : SampleSpace → κ → 𝓞 F}
  {T : OnePoint (𝓞 F) → A → ℝ → Prop} {d : ℝ}

/-- Extra tests are allowed. All finite tests are feasible together
precisely when the constant filtration meets them, in which case
this filtration is unique in the ball. -/
theorem profile_tests (full : A.HasFullNorm (∑ i, a i) V)
    (p : ℕ × I ↪ OnePoint (𝓞 F))
    (hit : ∀ j, T (p j) (A.digitPoint (a j.2) V) (profileInner (a j.2) (∑ i, a i))) :
    let x := A.digitPoint (∑ i, a i) V
    jointBound T ‖x‖ d ↔ (const x).MeetsConditions T d ∧
      ∀ Ω : LimitBundleFiltration A, Ω.MeetsConditions T d → ‖Ω‖ ≤ ‖x‖ → Ω = const x := by
  intro x
  refine ⟨fun bound => ?_,fun h => bound_of_meets h.1 (norm_const x).le⟩
  let q (n : ℕ) (j : Fin (n+1) × I) := p (n+j.1.val,j.2)
  let z (n : ℕ) (j : Fin (n+1) × I) := A.digitPoint (a j.2) V
  let b (n : ℕ) (j : Fin (n+1) × I) := profileInner (a j.2) (∑ i, a i)
  let m := fun n : ℕ => ((n+1 : ℕ) : ℝ≥0)
  have inj (n : ℕ) : (q n).Injective := by
    intro u v e
    have h := Prod.mk.inj (p.injective e)
    exact Prod.ext (Fin.ext (Nat.add_left_cancel h.1)) h.2
  have avoid (t : OnePoint (𝓞 F)) : ∀ᶠ n in atTop, ∀ j, q n j ≠ t := by
    have each (i : I) : ∀ᶠ n : ℕ in atTop, ∀ k ≥ n, p (k,i) ≠ t := by
      rw [eventually_forall_ge_atTop,← Nat.cofinite_eq_atTop]
      have h : Function.Injective (fun k => p (k,i)) := by
        intro l r e
        exact (Prod.mk.inj (p.injective e)).1
      exact h.tendsto_cofinite.eventually (eventually_cofinite_ne t)
    filter_upwards [eventually_all.2 each] with n off j
    exact off j.2 _ le_self_add
  have pos (n : ℕ) : 0 < m n := by unfold m; positivity
  have large : Tendsto (fun n => (m n : ℝ)) atTop atTop := by
    simpa only [m,NNReal.coe_natCast,Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  let H (n : ℕ) := hnFiltration (markedPointEmbedding (inj n)) (z n)
  have eq (n : ℕ) : H n = m n • const x := by
    simpa only [Fintype.card_fin,const_smul] using
      repeated_profiles (markedPointEmbedding (inj n)) full
  have energy (n : ℕ) :
      ‖H n‖^2 + 2*(H n).degree + (m n*‖x‖)^2 ≤ 2*m n*((∑ j, b n j)+0) := by
    have value : ∑ j, b n j = m n*‖x‖^2 := by
      rw [Fintype.sum_prod_type]
      simp only [b,← profileInner_sum_left full.isCompactlySupported,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,m,NNReal.coe_natCast,x,full.norm_sq_eq]
    rw [value,eq,← const_smul,degree_const,norm_const,CatZeroCone.norm_smul]
    exact le_of_eq (by ring)
  have ok (n : ℕ) (j) : T (q n j) (z n j) (b n j) := hit (n+j.1.val,j.2)
  have criterion := families_criterion (I := fun n => Fin (n+1) × I) (d := d)
    (q := q) (z := z) (b := b) (T := T) (ρ := ‖x‖) (ε := fun _ => 0) (m := m)
    inj ok avoid pos large tendsto_const_nhds energy
  obtain ⟨Ω,meets,_,lim,only⟩ := criterion.mp bound
  have same : Ω = const x := by
    refine tendsto_nhds_unique lim (tendsto_const_nhds.congr' ?_)
    exact Eventually.of_forall fun n => by
      change const x = (m n)⁻¹ • H n
      rw [eq,inv_smul_smul₀ (pos n).ne']
  subst Ω
  exact ⟨meets,only⟩

end JetGeometry
