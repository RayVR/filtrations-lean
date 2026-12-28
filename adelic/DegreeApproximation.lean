import LocalScore

/-!
# Approximating a filtration with degree control

First prescribe a total mass. On any infinite set choose
enough points that the common scale lies below the radius
for the desired local score. The loss in the sum can be
arbitrarily small at the prescribed mass.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration CatZeroCone Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω P : LimitBundleFiltration A} {S : Set (OnePoint F)} {D : ℝ}

omit [Field F] [NumberField F] in
/-- Prescribe the mass before choosing the scale. Every
point can satisfy the same cofinite condition. -/
theorem sample_at_mass (many : S.Infinite) {M : ℝ} (mp : 0 < M) {r : ℝ≥0} (rp : 0 < r)
    {p : OnePoint F → Prop} (good : ∀ᶠ s in cofinite, p s) :
    ∃ (n : ℕ) (t : ℝ≥0) (ν : Fin (n+1) ↪ OnePoint F), 0 < t ∧ t ≤ r ∧
      (Fintype.card (Fin (n+1)) : ℝ) * t = M ∧ (∀ i, ν i ∈ S) ∧ ∀ i, p (ν i) := by
  let mass : ℝ≥0 := ⟨M,mp.le⟩
  have positive : 0 < mass := mp
  obtain ⟨n,large⟩ := exists_nat_gt (mass/r)
  have np : 0 < ((n+1 : ℕ) : ℝ≥0) := by positivity
  let t : ℝ≥0 := mass / (n+1 : ℕ)
  have tp : 0 < t := div_pos positive np
  have small : t ≤ r := (div_le_iff₀ np).mpr
    (((div_lt_iff₀ rp).mp (large.trans (show (n : ℝ≥0) < (↑(n+1 : ℕ) : ℝ≥0) by simp))).le.trans_eq
      (mul_comm _ _))
  have eq : (Fintype.card (Fin (n+1)) : ℝ) * t = M := by
    rw [Fintype.card_fin,← NNReal.coe_natCast,← NNReal.coe_mul]
    exact congrArg (fun x : ℝ≥0 => (x : ℝ)) (mul_div_cancel₀ mass np.ne')
  let T := {s | s ∈ S ∧ p s}
  have inf : T.Infinite := frequently_cofinite_iff_infinite.mp
    ((frequently_cofinite_iff_infinite.mpr many).and_eventually good)
  let u := inf.natEmbedding
  let ν : Fin (n+1) ↪ OnePoint F :=
    (Fin.valEmbedding.trans u).trans (Function.Embedding.subtype (· ∈ T))
  exact ⟨n,t,ν,tp,small,eq,fun i => (u i.val).property.1,fun i => (u i.val).property.2⟩

variable (many : S.Infinite)
  (near : ∀ b : ℝ, b < ‖P‖^2 → ∃ r : ℝ≥0, 0 < r ∧
    ∀ᶠ s in cofinite, ∀ t : ℝ≥0, t ≤ r → ∃ x, t * b ≤ localScore Ω s t x)
  (bound : ∀ {I : Type} [Fintype I] (ν : I ↪ OnePoint F), (∀ i, ν i ∈ S) →
    ∀ z : I → A, (∑ i, localParabolicDegree (ν i) (z i) Ω) ≤
      D + ⟪P,hnFiltration ν z⟫)

include many near bound

/-- For any prescribed mass M, the degree and the squared
distance share a single budget. The input may have infinite degree. -/
theorem degree_approximation {M ε : ℝ} (mp : 0 < M) (ep : 0 < ε) :
    ∃ H ∈ hnClosure A, H.HasFiniteDegree ∧
      2*H.degree + M * dist P H ^ 2 ≤ 2*D + ε := by
  let b := ‖P‖^2 - ε/M
  obtain ⟨r,rp,good⟩ := near b (sub_lt_self _ (div_pos ep mp))
  obtain ⟨n,t,ν,tp,small,eq,inside,usable⟩ := sample_at_mass many mp rp good
  choose x hx using fun i => usable i t small
  have lower := Finset.sum_le_sum (s := Finset.univ) fun i _ => hx i
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,eq] at lower
  have combined := score_cost ν x tp (bound ν inside
    (fun i => t • x i))
  rw [NNReal.coe_mul,NNReal.coe_natCast,eq] at combined
  let H := meanHNFiltration x ν t
  have nn : 0 ≤ ∑ i, t * dist (x i) (H.fibre (ν i))^2 := by positivity
  refine ⟨H,subset_closure ⟨Fin (n+1),inferInstance,ν,fun i => t • x i,
    (Fintype.card (Fin (n+1)) * t)⁻¹,rfl⟩,finite_mean ν x t,?_⟩
  unfold b at lower
  rw [mul_sub,mul_div_cancel₀ _ mp.ne'] at lower
  unfold H at *
  linarith only [lower,combined,nn]

/-- Closedness retains the degree bound as the mass tends to
infinity and the permitted loss tends to zero. -/
theorem degree_from_tests : P ∈ hnClosure A ∧ P.DegreeLE D := by
  let B := {q : LimitBundleFiltration A × ℝ | q.1 ∈ hnClosure A ∧ q.1.DegreeLE q.2}
  have closed : IsClosed B := (((adelic_subcone A).isClosed).preimage continuous_fst).inter
    (isClosed_degreeLE A)
  change (P,D) ∈ B
  rw [← closed.closure_eq,Metric.mem_closure_iff]
  intro ε ep
  let M := (2*|D| + ε + 1) / ε^2
  have pos : 0 < M := by unfold M; positivity
  obtain ⟨H,mem,finite,gain⟩ := degree_approximation many near bound pos ep
  have price : H.DegreeLE (D+ε/2) := finite.degreeLE.mono
    (by linarith only [gain,mul_nonneg pos.le (sq_nonneg (dist P H))])
  have close : dist P H < ε := by
    apply lt_of_pow_lt_pow_left₀ 2 ep.le
    apply lt_of_mul_lt_mul_left _ pos.le
    have eq : M*ε^2 = 2*|D| + ε + 1 := div_mul_cancel₀ _ (by positivity)
    linarith only [eq,gain,degree_nonneg H,le_abs_self D]
  refine ⟨(H,D+ε/2),⟨mem,price⟩,?_⟩
  rw [Prod.dist_eq,max_lt_iff]
  exact ⟨close,by rw [Real.dist_eq,abs_lt]; constructor <;> linarith⟩

end JetGeometry
