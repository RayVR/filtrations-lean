import ProjectionSamples

/-!
# Reconstruction without access to the fibres

For each point choose an approximate maximizer of the local
quadratic test. No two choices have to use the same information.
The normalized means of the choices converge to the nearest
point of the closed cone. The input can lie outside that cone.
-/

noncomputable section
open NumberField CatZeroCone ParabolicBundle LimitBundleFiltration Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω P : LimitBundleFiltration A} {D : Type*} {l : Filter D}
  {J : D → Type} [∀ n, Fintype (J n)] [∀ n, Nonempty (J n)]
  (μ : ∀ n, J n ↪ OnePoint F) (t : D → ℝ≥0) {ε : D → ℝ}

/-- The scales tend to zero and the masses tend to infinity.
At every point the error divided by the scale tends to zero
uniformly in the sample. The choices may be unbounded. -/
theorem projection_recovery (finite : Ω.HasFiniteDegree)
    (nearest : IsGradientOn (hnClosure A) (fun H => ⟪Ω,H⟫) P)
    (pos : ∀ᶠ n in l, 0 < t n) (small : Tendsto t l (𝓝 0))
    (large : Tendsto (fun n => (Fintype.card (J n) : ℝ) * t n) l atTop)
    (x : ∀ n, J n → A) (error : Tendsto ε l (𝓝 0))
    (near : ∀ᶠ n in l, ∀ j y, localScore Ω (μ n j) (t n) y ≤
      localScore Ω (μ n j) (t n) (x n j) + t n * ε n) :
    Tendsto (fun n => meanHNFiltration (x n) (μ n) (t n)) l (𝓝 P) := by
  let Q := fun a : LimitBundleFiltration A => 2*⟪Ω,a⟫ - ‖a‖^2
  have cont : Continuous Q := by unfold Q; fun_prop
  have exactValue : ⟪Ω,P⟫ = ‖P‖^2 := nearest.apply_self_eq_norm_sq
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  have strict : ‖P‖^2 - δ^2 < Q P := by
    unfold Q
    linarith only [exactValue,pow_pos hd 2]
  have dense := mem_closure_iff_frequently.mp nearest.mem
  obtain ⟨_,⟨I,fin,ν,z,c,rfl⟩,good⟩ :=
    (dense.and_eventually ((cont.tendsto P).eventually_const_lt strict)).exists
  let q := Q (c • hnFiltration ν z)
  have gap : ‖P‖^2 - q < δ^2 := by linarith only [show ‖P‖^2 - δ^2 < q from good]
  have scale : ∀ᶠ n in l, t n * c * Nat.card I ≤ 1 := by
    have lim : Tendsto (fun n => t n * c * Nat.card I) l (𝓝 0) := by
      simpa using (small.mul_const c).mul_const (Nat.card I : ℝ≥0)
    exact lim.eventually_le_const zero_lt_one
  have loss : Tendsto (fun n => (2*Ω.degree + Fintype.card I * (t n * |q|)) /
      ((Fintype.card (J n) : ℝ) * t n)) l (𝓝 0) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul
      ((NNReal.tendsto_coe.mpr small).mul_const _))).div_atTop large
  have lim : Tendsto (fun n => ‖P‖^2 - q + ε n +
      (2*Ω.degree + Fintype.card I * (t n * |q|)) / ((Fintype.card (J n) : ℝ) * t n))
      l (𝓝 (‖P‖^2 - q)) := by
    simpa only [add_zero] using ((error.const_add (‖P‖^2 - q)).add loss)
  filter_upwards [pos,scale,near,lim.eventually_lt_const gap] with n hp hs choose bound
  rw [dist_comm]
  exact lt_of_pow_lt_pow_left₀ 2 hd.le
    ((projection_error (ν := ν) (z := z) (c := c) (μ n) (x n) finite nearest hp
      (le_add_right hs) choose).trans_lt bound)

/-- A solution always exists. The projection is the limit for
every sequence of admissible choices. The rule uses just the
local degree functions at the specified points. -/
theorem projection_from_tests (finite : Ω.HasFiniteDegree)
    (nearest : IsGradientOn (hnClosure A) (fun H => ⟪Ω,H⟫) P)
    (pos : ∀ n, 0 < t n) (small : Tendsto t l (𝓝 0))
    (large : Tendsto (fun n => (Fintype.card (J n) : ℝ) * t n) l atTop) :
    let good := fun x : ∀ n, J n → A => ∀ n j y, localScore Ω (μ n j) (t n) y ≤
      localScore Ω (μ n j) (t n) (x n j) + t n * (t n : ℝ)
    (∃ x, good x) ∧ ∀ x, good x →
      Tendsto (fun n => meanHNFiltration (x n) (μ n) (t n)) l (𝓝 P) := by
  intro good
  constructor
  · have positive (n) : 0 < (t n : ℝ) := by exact_mod_cast pos n
    choose x hx using fun n j =>
      exists_local_choice Ω (μ n j) (t n) (mul_pos (positive n) (positive n))
    exact ⟨x,hx⟩
  intro x hx
  exact projection_recovery μ t finite nearest (Eventually.of_forall pos) small large x
    (NNReal.tendsto_coe.mpr small) (Eventually.of_forall hx)

end JetGeometry
