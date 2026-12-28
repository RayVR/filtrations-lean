import JointEstimates

/-!
# Reconstruction from asymptotically sharp finite families

The families must eventually avoid each given point. Their scales tend
to infinity. A single inequality for the norm and degree of each
Harder–Narasimhan filtration replaces the requirement of infinitely
many individually sharp tests. Its additive error can tend to zero.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration FiltrationCone CatZeroCone Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {T : OnePoint (𝓞 F) → A → ℝ → Prop} {ρ d : ℝ}
  {I : ℕ → Type} [∀ n, Fintype (I n)] {q : ∀ n, I n → OnePoint (𝓞 F)}
  {z : ∀ n, I n → A} {b : ∀ n, I n → ℝ} {m : ℕ → ℝ≥0} {ε : ℕ → ℝ}

variable (inj : ∀ n, (q n).Injective) (ok : ∀ n a, T (q n a) (z n a) (b n a))
  (avoid : ∀ p, ∀ᶠ n in atTop, ∀ a, q n a ≠ p)
  (pos : ∀ n, 0 < m n) (large : Tendsto (fun n => (m n : ℝ)) atTop atTop)
  (small : Tendsto ε atTop (𝓝 0))

local notation "Hₙ(" n ")" => hnFiltration (markedPointEmbedding (inj n)) (z n)
local notation "Mₙ(" n ")" => (m n)⁻¹ • Hₙ(n)

variable (energy : ∀ n, ‖hnFiltration (markedPointEmbedding (inj n)) (z n)‖^2 +
  2*(hnFiltration (markedPointEmbedding (inj n)) (z n)).degree +
  (m n*ρ)^2 ≤ 2*m n*((∑ a, b n a)+ε n))

include inj ok avoid pos large small energy in
/-- All finite selections pass the numerical test if and only if a
unique filtration in the ball satisfies them. The normalized
filtrations converge to it and its norm is exactly the radius. -/
theorem families_criterion :
    jointBound T ρ d ↔
      ∃ Ω : LimitBundleFiltration A, Ω.MeetsConditions T d ∧ ‖Ω‖ = ρ ∧
        Tendsto (fun n => Mₙ(n)) atTop (𝓝 Ω) ∧
        ∀ Ψ : LimitBundleFiltration A, Ψ.MeetsConditions T d → ‖Ψ‖ ≤ ρ → Ψ = Ω := by
  refine ⟨fun bound => ?_,fun ⟨_,meets,sz,_⟩ => bound_of_meets meets sz.le⟩
  have finite (n : ℕ) : (Mₙ(n)).HasFiniteDegree :=
    ⟨_, (isGradientOn_hnFiltration ..).mem.degreeLE.smul _⟩
  have vanishes (r : ℝ) :
      Tendsto (fun n => 2*(ε n+r)/(m n : ℝ)) atTop (𝓝 0) :=
    ((small.add_const r).const_mul 2).div_atTop large
  have norms : Tendsto (fun n => ‖Mₙ(n)‖) atTop (𝓝 ρ) := by
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    filter_upwards [(vanishes d).eventually_lt_const (pow_pos hδ 2)] with n hn
    apply lt_of_pow_lt_pow_left₀ 2 hδ.le
    rw [Real.dist_eq,sq_abs]
    exact (family_norm_error bound (inj n) (ok n) (pos n) (energy n)).trans_lt hn
  have costs (S : ℝ) :
      Tendsto (fun n => d + ε n + S^2/(2*m n)) atTop (𝓝 d) := by
    simpa using (small.const_add d).add
      ((large.const_mul_atTop (by norm_num : (0:ℝ) < 2)).const_div_atTop (S^2))
  have others {J : Type} [Fintype J] {r : J → OnePoint (𝓞 F)} {y : J → A} {c : J → ℝ}
      (good : ∀ a, T (r a) (y a) (c a)) (j : r.Injective) :
      ∀ᶠ n in atTop, (∑ a, c a) - (d + ε n + (∑ a, ‖y a‖)^2/(2*m n)) ≤
        parabolicDegree (markedPointEmbedding j) y (Mₙ(n)) := by
    filter_upwards [eventually_all.2 fun a => avoid (r a)] with n off
    rw [← sub_sub,← sub_sub]
    exact transfer_tests bound (inj n) (ok n) (pos n) (energy n) j good fun a u => off u a
  have near (k : ℕ) : ∀ᶠ n in atTop,
      dist (Mₙ(n)) (Mₙ(k))^2 ≤ 2*(ε k+(d+1))/m k := by
    let S := ∑ a, ‖z k a‖
    have h := ((norms.pow 2).sub_const (ρ^2)).add
      ((((costs S).const_add (ε k)).const_mul 2).div_const (m k : ℝ))
    have lt : ρ^2-ρ^2 + 2*(ε k+d)/m k < 2*(ε k+(d+1))/m k := by
      have hpos : 0 < (m k : ℝ) := pos k
      rw [sub_self,zero_add]
      exact (div_lt_div_iff_of_pos_right hpos).mpr (by linarith)
    filter_upwards [others (ok k) (inj k), h.eventually_lt_const lt] with n hn hs
    exact (distance_to_family (inj k) (pos k) (energy k) (finite n) hn).trans hs.le
  obtain ⟨Ω,lim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_eventually_dist_sq_le near (vanishes (d+1)))
  have passed {J : Type} [Fintype J] {r : J → OnePoint (𝓞 F)} {y : J → A} {c : J → ℝ}
      (good : ∀ a, T (r a) (y a) (c a)) (j : r.Injective) :
      Ω.HasFiniteDegree ∧ ∑ a, c a - d ≤ parabolicDegree (markedPointEmbedding j) y Ω :=
    (isClosed_le_parabolicDegree ..).mem_of_tendsto
      (lim.prodMk_nhds ((costs _).const_sub _))
      ((others good j).mono fun n hn => ⟨finite n,hn⟩)
  have size : ‖Ω‖ = ρ := tendsto_nhds_unique
    (lim.dist (tendsto_const_nhds (x := (0 : LimitBundleFiltration A)))) norms
  refine ⟨Ω,⟨(passed (r := Empty.elim) (y := nofun) (c := nofun) nofun nofun).1,
    fun _ _ _ _ _ good j => (passed good j).2⟩,size,lim,?_⟩
  intro Ψ meets short
  have close : dist Ψ Ω^2 ≤ ‖Ψ‖^2-ρ^2 + 0 :=
    le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist lim).pow 2)
      ((vanishes d).const_add _) fun n =>
        distance_to_family (inj n) (pos n) (energy n) meets.finite (meets.sum_sub_le (ok n) (inj n))
  have zero : dist Ψ Ω^2 = 0 := by
    have h := pow_le_pow_left₀ (CatZeroCone.norm_nonneg Ψ) short 2
    linarith [sq_nonneg (dist Ψ Ω)]
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp zero)

end JetGeometry
