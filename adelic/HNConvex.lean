import ConeSamples
import HNReconstruction
import New.ModP.ParabolicBundle.HNFiltration.FullContact

/-!
# The closure of the scaled filtrations is a convex cone

Each sum of two rays can be approximated by individual rays.
Continuity gives the result for two arbitrary limits. In this
cone the sum is twice the geodesic midpoint.
-/

noncomputable section
open ParabolicBundle LimitBundleFiltration CatZeroCone RankModule Filter Topology
open scoped NNReal

namespace JetGeometry

variable {K : Type} [Field K] [Infinite K] {M : RankModule K}
  {X : Type*} [CatZeroCone X] [WeightCone K M X] {Ω Ψ : LimitBundleFiltration X}

/-- Nonnegative multiples stay in the closure. -/
theorem hnClosure_smul (member : Ω ∈ hnClosure X) (c : ℝ≥0) : c • Ω ∈ hnClosure X := by
  refine map_mem_closure (f := fun a : LimitBundleFiltration X => c • a) (by fun_prop)
    member ?_
  rintro _ ⟨I,fin,ν,z,r,rfl⟩
  exact ⟨I,fin,ν,z,c*r,smul_smul ..⟩

variable
    (contact : ∀ {I : Type} [Fintype I] (ν : I ↪ OnePoint K) (z : I → X),
      ∀ {s}, s ∉ Set.range ν → ∀ {r : ℝ≥0}, r * Nat.card I ≤ 1+r →
        r * ‖hnFiltration ν z‖^2 ≤
          localParabolicDegree s (r • (hnFiltration ν z).fibre s) (hnFiltration ν z))

include contact

/-- One finite set of distinct points suffices to approximate
the sum to any prescribed accuracy. -/
private theorem sum_rays {I J : Type} [Fintype I] [Fintype J]
    (ν : I ↪ OnePoint K) (ρ : J ↪ OnePoint K) (z : I → X) (y : J → X) (c d : ℝ≥0) :
    c • hnFiltration ν z ∔ d • hnFiltration ρ y ∈ hnClosure X := by
  let h := hnFiltration ν z
  let k := hnFiltration ρ y
  let a := c • h ∔ d • k
  let r := ((Nat.card I + Nat.card J + 1 : ℕ) : ℝ≥0)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have scale (m : ℕ) (le : m ≤ Nat.card I + Nat.card J + 1) : r * m ≤ 1+r :=
    le_add_right (inv_mul_le_one_of_le₀ (by exact_mod_cast le) zero_le)
  have off := (Set.finite_range ν).eventually_cofinite_notMem.and
    (Set.finite_range ρ).eventually_cofinite_notMem
  obtain ⟨s,avoid⟩ := Filter.Eventually.exists_embedding off
  apply Metric.mem_closure_iff.mpr
  intro ε he
  let B := ((c : ℝ) + d) * ‖a‖^2
  have Bpos : 0 < B+1 := by unfold B; positivity
  let u := (ε^2 / (B+1)).toNNReal
  have hp : 0 < u := Real.toNNReal_pos.mpr (by positivity)
  have less : ((c : ℝ) + d) * u * ‖a‖^2 < ε^2 := by
    have eq : (u : ℝ) * (B+1) = ε^2 := by
      rw [show (u : ℝ) = ε^2/(B+1) from Real.coe_toNNReal _ (by positivity)]
      exact div_mul_cancel₀ _ Bpos.ne'
    unfold B at eq
    linarith only [eq,show (0 : ℝ) < u by exact_mod_cast hp]
  let δ := ε^2 - ((c : ℝ) + d) * u * ‖a‖^2
  have positive : 0 < ((r*u : ℝ≥0) : ℝ) * δ :=
    mul_pos (by exact_mod_cast mul_pos hr hp) (sub_pos.mpr less)
  let E := 2 * (c * h.degree + d * k.degree)
  obtain ⟨n,hn⟩ := exists_nat_gt (E / (((r*u : ℝ≥0) : ℝ) * δ))
  let μ := (Fin.valEmbedding (n := n+1)).trans s
  let m := (Fintype.card (Fin (n+1)) : ℝ≥0) * (r*u)
  let H := meanHNFiltration (fun i => a.fibre (μ i)) μ (r*u)
  have big : E < (m : ℝ) * δ := by
    rw [div_lt_iff₀ positive] at hn
    unfold m
    rw [NNReal.coe_mul,NNReal.coe_natCast,Fintype.card_fin,mul_assoc]
    exact hn.trans (mul_lt_mul_of_pos_right (by simp) positive)
  have estimate : (m : ℝ) * (dist a H^2 - ((c : ℝ) + d) * u * ‖a‖^2) ≤ E :=
    cone_sample_bound μ (isGradientOn_hnFiltration ν z).mem (isGradientOn_hnFiltration ρ y).mem
      (fun i => contact ν z (avoid i).1 (scale _ (by omega)))
      (fun i => contact ρ y (avoid i).2 (scale _ (by omega))) c d (mul_pos hr hp)
  refine ⟨H,⟨Fin (n+1),inferInstance,μ,fun i => (r*u) • a.fibre (μ i),m⁻¹,rfl⟩,?_⟩
  have sq := lt_of_mul_lt_mul_left (estimate.trans_lt big) m.coe_nonneg
  exact lt_of_pow_lt_pow_left₀ 2 he.le ((sub_lt_sub_iff_right _).mp sq)

/-- The closure of the rays contains the sum, hence every
nonnegative combination of two of its points. -/
theorem hnClosure_add (left : Ω ∈ hnClosure X) (right : Ψ ∈ hnClosure X) :
    Ω ∔ Ψ ∈ hnClosure X := by
  have closed : IsClosed (hnClosure X) := isClosed_closure
  refine closed.closure_subset (map_mem_closure₂ (f := (· ∔ ·)) (by fun_prop) left right ?_)
  rintro _ ⟨I,fin,ν,z,c,rfl⟩ _ ⟨J,fin',ρ,y,d,rfl⟩
  exact sum_rays contact ν ρ z y c d

end JetGeometry
