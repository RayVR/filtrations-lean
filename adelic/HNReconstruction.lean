import FibreSamples

/-!
# Which filtrations can be recovered from their fibres?

Take the metric closure of all nonnegative multiples of finite
Harder–Narasimhan filtrations. Suppose that each such filtration
has full contact away from its marks at small scales. Membership
in the closure is equivalent to recovery by any sequence of
finite samples with shrinking scale and diverging total mass.
-/

noncomputable section
open ParabolicBundle LimitBundleFiltration CatZeroCone RankModule Filter Topology
open scoped NNReal

namespace JetGeometry

variable {K : Type} [Field K] [Infinite K] {M : RankModule K}

/-- All metric limits of nonnegative multiples of filtrations
of finitely marked bundles. The number of marks is unrestricted. -/
def hnClosure (X : Type*) [CatZeroCone X] [WeightCone K M X] : Set (LimitBundleFiltration X) :=
  closure {a | ∃ (I : Type) (_ : Fintype I) (ν : I ↪ OnePoint K) (z : I → X) (c : ℝ≥0),
    a = c • hnFiltration ν z}

variable {X : Type*} [CatZeroCone X] [WeightCone K M X] {Ω Ψ : LimitBundleFiltration X}

/-- Every limit of scaled finite marked filtrations belongs
to the closure, even if the data did not come from its fibres. -/
theorem mem_hnClosure_of_limit {D : Type*} {l : Filter D} [l.NeBot]
    {I : D → Type} [∀ n, Fintype (I n)] (ν : ∀ n, I n ↪ OnePoint K)
    (z : ∀ n, I n → X) (c : D → ℝ≥0)
    (lim : Tendsto (fun n => c n • hnFiltration (ν n) (z n)) l (𝓝 Ω)) :
    Ω ∈ hnClosure X :=
  mem_closure_of_tendsto lim (Eventually.of_forall fun n =>
    ⟨I n,inferInstance,ν n,z n,c n,rfl⟩)

variable {D : Type*} {l : Filter D}
  {J : D → Type} [∀ n, Fintype (J n)] [∀ n, Nonempty (J n)]
  (μ : ∀ n, J n ↪ OnePoint K) (t : D → ℝ≥0)

local notation "sample(" a ", " n ")" =>
  meanHNFiltration (fun j => LimitBundleFiltration.fibre a (μ n j)) (μ n) (t n)

variable (pos : ∀ᶠ n in l, 0 < t n) (small : Tendsto t l (𝓝 0))
  (large : Tendsto (fun n => (Fintype.card (J n) : ℝ) * t n) l atTop)

include pos small large in
/-- The degree and the finite set of old marks disappear after
normalization. The finite samples need not be nested. -/
private theorem on_ray {I : Type} [Fintype I] (ν : I ↪ OnePoint K) (z : I → X) (c : ℝ≥0)
    (hit : ∀ {s}, s ∉ Set.range ν → ∀ {r : ℝ≥0}, r * Nat.card I ≤ 1+r →
      r * ‖hnFiltration ν z‖^2 ≤
        localParabolicDegree s (r • (hnFiltration ν z).fibre s) (hnFiltration ν z)) :
    Tendsto (fun n => sample(c • hnFiltration ν z,n)) l (𝓝 (c • hnFiltration ν z)) := by
  let h := hnFiltration ν z
  let a := c • h
  have finite : a.HasFiniteDegree := ⟨_,((isGradientOn_hnFiltration ν z).mem.degreeLE).smul c⟩
  have scales : ∀ᶠ n in l, (t n * c) * Nat.card I ≤ 1 := by
    have lim : Tendsto (fun n => (t n * c) * Nat.card I) l (𝓝 0) := by
      simpa using (small.mul_const c).mul_const (Nat.card I : ℝ≥0)
    exact lim.eventually_le_const zero_lt_one
  have ratio : Tendsto (fun n =>
      2 * (a.degree + Fintype.card I * (2*(t n : ℝ)*‖a‖^2)) /
        ((Fintype.card (J n) : ℝ) * t n)) l (𝓝 0) := by
    exact (tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul (NNReal.tendsto_coe.mpr small)).mul_const _)))).div_atTop large
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [pos,scales,ratio.eventually_lt_const (pow_pos he 2)] with n hp scale bound
  have full (s) (off : s ∉ Set.range ν) :
      t n * ‖a‖^2 ≤ localParabolicDegree s (t n • a.fibre s) a := by
    have h₁ := mul_le_mul_of_nonneg_left (hit off (le_add_right scale)) c.coe_nonneg
    unfold a h
    rw [CatZeroCone.norm_smul,fibre_smul,smul_smul,localParabolicDegree_smul_right]
    rw [NNReal.coe_mul] at h₁
    convert h₁ using 1
    ring
  rw [dist_comm]
  exact lt_of_pow_lt_pow_left₀ 2 he.le
    ((sample_distance_sq ν (μ n) hp finite full).trans_lt bound)

include pos small large in
/-- A test for membership that uses any one admissible family of
samples. One family suffices, and membership gives every family. -/
theorem hn_reconstruction [l.NeBot]
    (contact : ∀ {I : Type} [Fintype I] (ν : I ↪ OnePoint K) (z : I → X),
      ∀ {s}, s ∉ Set.range ν → ∀ {r : ℝ≥0}, r * Nat.card I ≤ 1+r →
        r * ‖hnFiltration ν z‖^2 ≤
          localParabolicDegree s (r • (hnFiltration ν z).fibre s) (hnFiltration ν z)) :
    Ω ∈ hnClosure X ↔ Tendsto (fun n => sample(Ω,n)) l (𝓝 Ω) := by
  constructor
  · intro member
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨a,⟨I,fin,ν,z,c,rfl⟩,near⟩ := Metric.mem_closure_iff.mp member (ε/3) (by positivity)
    let a := c • hnFiltration ν z
    have lim := on_ray μ t pos small large ν z c (contact ν z)
    filter_upwards [pos,Metric.tendsto_nhds.mp lim (ε/3) (by positivity)] with n hp close
    have stable : dist sample(Ω,n) sample(a,n) ≤ dist Ω a := by
      refine (mean_stability (μ n) _ _ hp).trans ((div_le_iff₀ (by positivity)).mpr ?_)
      grw [dist_fibre_le]
      simp [mul_comm]
    have tri := dist_triangle4 sample(Ω,n) sample(a,n) a Ω
    rw [dist_comm a Ω] at tri
    change dist Ω a < ε/3 at near
    change dist sample(a,n) a < ε/3 at close
    linarith
  intro lim
  exact mem_hnClosure_of_limit μ (fun n j => t n • Ω.fibre (μ n j))
    (fun n => (Fintype.card (J n) * t n)⁻¹) lim

end JetGeometry
