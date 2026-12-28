import New.Lift.FullNorm.Curve

/-!
# Finite tests for one limit bundle filtration

An admissible triple consists of a point, a weight and a real
lower bound. A test uses finitely many triples at distinct points.
Compare the sum of the bounds, less a common degree allowance,
with the norm of the Harder–Narasimhan filtration times ρ.

Suppose that infinitely many distinct points admit weights t x
of norm t ρ with bound t ρ², for one t > 0. Under this hypothesis
the numerical tests characterize existence and uniqueness within
the ball of radius ρ. The proof uses the mean filtrations of
ParabolicBundle and the disjoint blocks of FullNorm.Curve.
-/

noncomputable section
open NumberField Filter Topology ParabolicBundle LimitBundleFiltration
open FiltrationCone CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {T : OnePoint (𝓞 F) → A → ℝ → Prop} {ρ d : ℝ} {t : ℝ≥0}
  {s : ℕ ↪ OnePoint (𝓞 F)} {x : ℕ → A}
  {Ω : LimitBundleFiltration A}

/-- The numerical inequality for each finite choice of admissible
triples, with no unknown filtration in the inequality. -/
def jointBound (T : OnePoint (𝓞 F) → A → ℝ → Prop) (ρ d : ℝ) : Prop :=
  ∀ ⦃I : Type⦄ [Fintype I] {q : I → OnePoint (𝓞 F)} {z : I → A} {b : I → ℝ},
    (∀ i, T (q i) (z i) (b i)) → ∀ inj : q.Injective,
      ∑ i, b i - d ≤ ρ * ‖hnFiltration (markedPointEmbedding inj) z‖

theorem bound_of_meets (meets : Ω.MeetsConditions T d) (short : ‖Ω‖ ≤ ρ) :
    jointBound T ρ d := by
  intro I _ q z b ok inj
  exact (meets.sum_sub_le ok inj).trans
    ((parabolicDegree_le_inner_hnFiltration _ _ meets.finite).trans
      ((inner_le_norm_mul_norm ..).trans (mul_le_mul_of_nonneg_right short (norm_nonneg _))))

/-- A block of points from the sequence, indexed by n through 2n. -/
def block (s : ℕ ↪ OnePoint (𝓞 F)) (n : ℕ) : Fin (n+1) ↪ OnePoint (𝓞 F) :=
  ⟨fun i => s (n+i),s.injective.comp ((add_right_injective n).comp Fin.val_injective)⟩

omit [NumberField F] in
theorem block_avoids (s : ℕ ↪ OnePoint (𝓞 F)) (q : OnePoint (𝓞 F)) :
    ∀ᶠ n : ℕ in atTop, ∀ i, block s n i ≠ q := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ k ≥ n, s k ≠ q := by
    rw [eventually_forall_ge_atTop,← Nat.cofinite_eq_atTop]
    exact s.injective.tendsto_cofinite.eventually (eventually_cofinite_ne q)
  exact h.mono fun n hn i => hn (n+i) le_self_add

/-- A normalized Harder–Narasimhan filtration on one block. -/
def mean (s : ℕ ↪ OnePoint (𝓞 F)) (x : ℕ → A) (t : ℝ≥0) (n : ℕ) :=
  meanHNFiltration (fun i : Fin (n+1) => x (n+i)) (markedPointEmbedding (block s n).injective) t

/-- The sum of the scalar factors of the weights in a block. -/
def mass (t : ℝ≥0) (n : ℕ) : ℝ := Fintype.card (Fin (n+1)) * t

theorem div_mass_zero (t : ℝ≥0) (b : ℝ) :
    Tendsto (fun n => b / mass t n) atTop (𝓝 0) := by
  simpa [mass,div_mul_eq_div_div_swap,Function.comp_def] using
    (tendsto_const_div_atTop_nhds_zero_nat (b / t)).comp (tendsto_add_atTop_nat 1)

variable (pos : 0 < t) (size : ∀ j, ‖x j‖ = ρ)
  (attain : ∀ j, T (s j) (t • x j) (t * ρ^2))

include pos size attain in
/-- Any solution in the ball is close to every normalized mean. -/
theorem recovery_bound (meets : Ω.MeetsConditions T d) (short : ‖Ω‖ ≤ ρ) (n : ℕ) :
    dist Ω (mean s x t n)^2 ≤ 2*d / mass t n := by
  have tests (i : Fin (n+1)) : T (block s n i) (t • x (n+i)) (t * ρ^2) := attain _
  have bound := meets.sum_sub_le tests (block s n).injective
  unfold mean mass
  refine dist_meanHNFiltration_sq_le pos.ne' meets.finite short
    (fun i => (size (n+i)).le) ?_
  simpa [mul_assoc] using bound

include pos size attain in
/-- The blocks recover any solution, even if the degree allowance
is larger than necessary. -/
theorem recover (meets : Ω.MeetsConditions T d) (short : ‖Ω‖ ≤ ρ) :
    Tendsto (mean s x t) atTop (𝓝 Ω) := by
  refine Metric.tendsto_nhds.2 fun ε he => ?_
  filter_upwards [(div_mass_zero t (2*d)).eventually_lt_const (pow_pos he 2)] with n hn
  rw [dist_comm]
  exact lt_of_pow_lt_pow_left₀ 2 he.le
    ((recovery_bound pos size attain meets short n).trans_lt hn)

include pos size attain in
/-- Add arbitrary test weights to a block that misses their points.
The finite numerical inequality controls the parabolic degree of
the block mean up to a loss that tends to zero. -/
private theorem mean_tests (bound : jointBound T ρ d)
    {I : Type} [Fintype I] {q : I → OnePoint (𝓞 F)} {z : I → A} {b : I → ℝ}
    (ok : ∀ i, T (q i) (z i) (b i)) (inj : q.Injective) :
    ∀ᶠ n in atTop, ∑ i, b i - d - (∑ i, ‖z i‖)^2 / mass t n ≤
      parabolicDegree (markedPointEmbedding inj) z (mean s x t n) := by
  filter_upwards [eventually_all.2 fun i => block_avoids s (q i)] with n off
  let y (i : Fin (n+1)) := x (n+i)
  let v := Sum.elim (block s n) q
  let w := Sum.elim (fun i => t • y i) z
  let c := Sum.elim (fun _ : Fin (n+1) => (t : ℝ)*ρ^2) b
  have each : ∀ j, T (v j) (w j) (c j) := Sum.forall.2 ⟨fun i => attain (n+i),ok⟩
  have apart : v.Injective := (block s n).injective.sumElim inj fun i j => off j i
  refine le_parabolicDegree_meanHNFiltration (ν := markedPointEmbedding apart)
    (x := y) (z := z) (b := ∑ j, b j - d) pos.ne' (fun i => (size (n+i)).ge) ?_
  calc ∑ i, t * ‖y i‖^2 + (∑ j, b j - d)
    _ = ∑ j, c j - d := by simp [c,y,size,add_sub_assoc]
    _ ≤ _ := bound each apart

include pos size attain in
/-- The finite numerical tests suffice. The points chosen to
construct a solution need no bound on their ordinary heights. -/
theorem exists_of_bound (bound : jointBound T ρ d) :
    ∃ Ω : LimitBundleFiltration A, Ω.MeetsConditions T d ∧ ‖Ω‖ ≤ ρ := by
  have finite (n : ℕ) : (mean s x t n).HasFiniteDegree :=
    ⟨_, (isGradientOn_hnFiltration ..).mem.degreeLE.smul _⟩
  have short (n : ℕ) : ‖mean s x t n‖ ≤ ρ :=
    norm_meanHNFiltration_le pos.ne' _ fun i => (size (n+i)).le
  have near (k : ℕ) : ∀ᶠ n in atTop,
      dist (mean s x t n) (mean s x t k)^2 ≤ 2*(d+1) / mass t k := by
    have tests (i : Fin (k+1)) : T (block s k i) (t • x (k+i)) (t * ρ^2) := attain _
    filter_upwards [mean_tests pos size attain bound tests (block s k).injective,
      (div_mass_zero t _).eventually_le_const one_pos] with n large small
    refine dist_meanHNFiltration_sq_le pos.ne' (finite n) (short n)
      (fun i => (size (k+i)).le) (le_trans ?_ large)
    grw [small]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    push_cast
    linarith
  obtain ⟨Ω,limit⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_eventually_dist_sq_le near (div_mass_zero t _))
  have passed {I : Type} [Fintype I] {q : I → OnePoint (𝓞 F)} {z : I → A} {b : I → ℝ}
      (ok : ∀ i, T (q i) (z i) (b i)) (inj : q.Injective) :
      Ω.HasFiniteDegree ∧ ∑ i, b i - d - 0 ≤ parabolicDegree (markedPointEmbedding inj) z Ω :=
    (isClosed_le_parabolicDegree ..).mem_of_tendsto
      (limit.prodMk_nhds ((div_mass_zero t _).const_sub _))
      ((mean_tests pos size attain bound ok inj).mono fun n le => ⟨finite n,le⟩)
  refine ⟨Ω,⟨(passed (q := Empty.elim) (z := nofun) (b := nofun) nofun nofun).1,?_⟩,?_⟩
  · intro I _ q z b ok inj
    simpa only [sub_zero] using (passed ok inj).2
  exact le_of_tendsto' (limit.dist (tendsto_const_nhds (x := (0 : LimitBundleFiltration A)))) short

include pos size attain in
/-- One filtration satisfies all the tests exactly when the
numerical inequality holds for each finite selection. -/
theorem unique_iff :
    (∃! Ω : LimitBundleFiltration A, Ω.MeetsConditions T d ∧ ‖Ω‖ ≤ ρ) ↔
      jointBound T ρ d := by
  constructor
  · rintro ⟨Ω,⟨h,le⟩,_⟩
    exact bound_of_meets h le
  intro bound
  obtain ⟨Ω,h,le⟩ := exists_of_bound pos size attain bound
  exact ⟨Ω,⟨h,le⟩,fun _ k => tendsto_nhds_unique
    (recover pos size attain k.1 k.2) (recover pos size attain h le)⟩

end JetGeometry
