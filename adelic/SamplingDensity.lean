import BoundedSampling

/-!
# Exact sample sizes with a degree hypothesis

At the factorial scale consider objects approximable by their
truncations. For finite degree the critical ratio is the number
of observed points divided by the scale. That ratio must tend
to infinity. At degree zero it only has to stay away from zero.
All limits of ratios are along the given ultrafilter.
-/

noncomputable section
open NumberField ParabolicBundle RankModule LimitBundleFiltration WeightCone BundleFiltration
  CatZeroCone CatZeroCone.Ultralimit Filter Topology
open scoped NNReal

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {T : ℕ → Finset (OnePoint F)} {Ω Ψ : LimitBundleFiltration A} {D E : ℝ}

local notation "ratio" t:max => (fun n : ℕ => (Finset.card (t n) : ℝ) / Nat.factorial n)

omit [Field F] [NumberField F] in
private theorem density_limit (small : ¬ Tendsto (ratio T) (hyperfilter ℕ) atTop) :
    ∃ c : ℝ, 0 ≤ c ∧ Tendsto (ratio T) (hyperfilter ℕ) (𝓝 c) := by
  obtain ⟨b,hb⟩ := not_forall.mp (mt tendsto_atTop.2 small)
  have bounded : ∀ᶠ n in hyperfilter ℕ, ‖(ratio T) n‖ ≤ b := by
    filter_upwards [Ultrafilter.eventually_not.mpr hb] with n hn
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (ratio T) n)]
    exact (not_le.mp hn).le
  have lim := (hyperfilter ℕ).tendsto_limUnder_of_norm_le bounded
  exact ⟨_,ge_of_tendsto' lim (fun n => by positivity),lim⟩

/-- One observed point realizes every fixed truncation bound.
In the second case a positive limiting ratio suffices because
the normalized degrees of the representatives tend to zero. -/
theorem density_truncations (left : Ω.DegreeLE D) (right : Ψ.DegreeLE E)
    (size : Tendsto (ratio T) (hyperfilter ℕ) atTop ∨
      (D + E = 0 ∧ ¬ Tendsto (ratio T) (hyperfilter ℕ) (𝓝 0))) :
    ∃ s : ℕ → OnePoint F, (∀ᶠ n in hyperfilter ℕ, s n ∈ T n) ∧
      ∀ R : ℝ≥0, dist (Ω.truncate R) (Ψ.truncate R) ≤
        dist (movingFibre s Ω) (movingFibre s Ψ) := by
  obtain ⟨x,u,rx,lu,dx⟩ := left
  obtain ⟨y,v,ry,lv,dy⟩ := right
  have data : (∀ᶠ n in hyperfilter ℕ, 0 < (ratio T) n) ∧
      Tendsto (fun n => (u n + v n) / (ratio T) n) (hyperfilter ℕ) (𝓝 0) := by
    by_cases big : Tendsto (ratio T) (hyperfilter ℕ) atTop
    · refine ⟨big.eventually (eventually_gt_atTop 0),?_⟩
      simpa only [div_eq_mul_inv,mul_zero] using!
        (lu.add lv).mul (tendsto_inv_atTop_zero.comp big)
    obtain ⟨eq,nonzero⟩ := size.resolve_left big
    obtain ⟨c,hc,lim⟩ := density_limit big
    have pos := hc.lt_of_ne (by rintro rfl; contradiction)
    refine ⟨lim.eventually_const_lt pos,?_⟩
    simpa only [eq,zero_div] using! (lu.add lv).div lim pos.ne'
  refine sampled_truncations rx ry (q := fun n => (scale A n : ℝ))
    (fun n => by exact_mod_cast scale_pos A n) dx dy ?_ ?_
  · filter_upwards [data.1] with n hn
    by_contra empty
    have zero : (T n).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp empty)
    simp [zero] at hn
  change Tendsto (fun n => (u n + v n) / ((T n).card / (((n.factorial : ℕ) : ℝ≥0) : ℝ)))
    (hyperfilter ℕ) (𝓝 0)
  simpa only [NNReal.coe_natCast] using data.2

/-- In the admissible regimes one moving observation attains the
whole distance for two objects approximable by truncations. -/
theorem density_distance (left : Ω.DegreeLE D) (right : Ψ.DegreeLE E)
    (tx : Tendsto (fun n : ℕ => Ω.truncate n) atTop (𝓝 Ω))
    (ty : Tendsto (fun n : ℕ => Ψ.truncate n) atTop (𝓝 Ψ))
    (size : Tendsto (ratio T) (hyperfilter ℕ) atTop ∨
      (D + E = 0 ∧ ¬ Tendsto (ratio T) (hyperfilter ℕ) (𝓝 0))) :
    ∃ s : ℕ → OnePoint F, (∀ᶠ n in hyperfilter ℕ, s n ∈ T n) ∧
      dist (movingFibre s Ω) (movingFibre s Ψ) = dist Ω Ψ := by
  obtain ⟨s,mem,high⟩ := density_truncations left right size
  exact ⟨s,mem,((moving_contraction s).dist_le Ω Ψ).antisymm
    (le_of_tendsto' (tx.dist ty) (fun n => high n))⟩

/-- With finite degree as a prior hypothesis, the ratio must
tend to infinity. The lower bound even allows all fixed tests
and only needs a reference object of degree zero. -/
theorem finite_degree_threshold (A : FiltrationCone F) (T : ℕ → Finset (OnePoint F)) :
    Tendsto (ratio T) (hyperfilter ℕ) atTop ↔
    ∀ Ω Ψ : LimitBundleFiltration A, Ω.HasFiniteDegree → Ψ.HasFiniteDegree →
      Tendsto (fun n : ℕ => Ω.truncate n) atTop (𝓝 Ω) →
      (∀ t, Ω.fibre t = Ψ.fibre t ∧
        ∀ z : A, localParabolicDegree t z Ω = localParabolicDegree t z Ψ) →
      (∀ s : ℕ → OnePoint F, (∀ᶠ n in hyperfilter ℕ, s n ∈ T n) →
        movingFibre s Ω = movingFibre s Ψ) → Ω = Ψ := by
  constructor
  · intro big Ω Ψ hx hy tail _ same
    obtain ⟨s,mem,high⟩ := density_truncations hx.degreeLE hy.degreeLE (Or.inl big)
    exact eq_of_sampled_truncations tail (same s mem) high
  intro decides
  by_contra small
  obtain ⟨_,_,lim⟩ := density_limit small
  obtain ⟨_,r,Ω,Y,pos,zero,tail,all,far⟩ := bounded_density_family A lim
  have eq (a) := decides Ω (Y a) ⟨_,zero⟩ ⟨_,(all a).1⟩ tail (all a).2.2.1 (all a).2.2.2
  exact (dist_pos.mp (pos.trans_le (far (fun _ => false) (fun _ => true)
    (fun h => Bool.false_ne_true (congrFun h 0))))) ((eq _).symm.trans (eq _))

/-- With degree zero as a prior hypothesis the threshold is
strictly lower. A positive lower bound on the ratio suffices. -/
theorem degree_zero_threshold (A : FiltrationCone F) (T : ℕ → Finset (OnePoint F)) :
    (¬ Tendsto (ratio T) (hyperfilter ℕ) (𝓝 0)) ↔
    ∀ Ω Ψ : LimitBundleFiltration A, Ω.DegreeLE 0 → Ψ.DegreeLE 0 →
      Tendsto (fun n : ℕ => Ω.truncate n) atTop (𝓝 Ω) →
      (∀ t, Ω.fibre t = Ψ.fibre t ∧
        ∀ z : A, localParabolicDegree t z Ω = localParabolicDegree t z Ψ) →
      (∀ s : ℕ → OnePoint F, (∀ᶠ n in hyperfilter ℕ, s n ∈ T n) →
        movingFibre s Ω = movingFibre s Ψ) → Ω = Ψ := by
  constructor
  · intro big Ω Ψ hx hy tail _ same
    obtain ⟨s,mem,high⟩ := density_truncations hx hy (Or.inr ⟨add_zero _,big⟩)
    exact eq_of_sampled_truncations tail (same s mem) high
  intro decides lim
  obtain ⟨_,r,Ω,Y,pos,zero,tail,all,far⟩ := bounded_density_family A lim
  have eq (a) := decides Ω (Y a) zero (by simpa using (all a).1)
    tail (all a).2.2.1 (all a).2.2.2
  exact (dist_pos.mp (pos.trans_le (far (fun _ => false) (fun _ => true)
    (fun h => Bool.false_ne_true (congrFun h 0))))) ((eq _).symm.trans (eq _))

end JetGeometry
