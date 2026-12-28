import MarkedHeight
import FibreDegree

/-!
# A variational formula for degree with finite-height weights

At mass M the cost of a test is half of the sum of two squares
less a single pairing with the unnormalized HN filtration.
The cost controls both the degree of the normalized mean and
its squared distance from the target. Sharp tests need no
knowledge of the target's local parabolic degrees.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Filter Topology
open scoped NNReal RealInnerProductSpace Matrix nonZeroDivisors

namespace JetGeometry
variable {F I : Type} [Field F] [NumberField F] [Fintype I] {A : FiltrationCone F}
open IsDedekindDomain Metric
variable {Ω Ψ : LimitBundleFiltration A}

variable {S : Set (OnePoint F)} {D : ℝ}

local notation "m(" J "," t ")" => ((Fintype.card J : ℝ) * (t : ℝ))

section
variable (Ω : LimitBundleFiltration A) (ν : I ↪ OnePoint F) (x : I → A) (t : ℝ≥0)

/-- The scale t is common to all marks. The final pairing uses
the original HN filtration before division by the total mass. -/
def sampleCost : ℝ :=
  ((∑ i, t * ‖x i‖^2) + m(I,t) * ‖Ω‖^2) / 2 -
    ⟪Ω,hnFiltration ν (fun i => t • x i)⟫

/-- Every labelled mean pays both costs. -/
theorem sample_cost_lower [Nonempty I] (pos : 0 < t) :
    let H := meanHNFiltration x ν t
    H.degree + m(I,t)/2 * dist Ω H ^ 2 ≤ sampleCost Ω ν x t := by
  intro H
  have mp : 0 < m(I,t) := by positivity
  have eq : ⟪Ω,hnFiltration ν (fun i => t • x i)⟫ = m(I,t) * ⟪Ω,H⟫ := by
    unfold H meanHNFiltration
    rw [CatZeroCone.inner_smul_right,NNReal.coe_inv,NNReal.coe_mul,NNReal.coe_natCast,
      mul_inv_cancel_left₀ mp.ne']
  have main := mean_square ν x pos
  rw [NNReal.coe_mul,NNReal.coe_natCast] at main
  have nn : 0 ≤ ∑ i, t * dist (x i) (H.fibre (ν i))^2 := by positivity
  rw [sampleCost,eq,dist_sq_eq]
  unfold H at *
  linarith only [main,nn]

end

/-- Any infinite set supplies a test at the exact prescribed
mass, however small the permitted scale at each mark. -/
theorem sample_cost_upper (mem : Ω ∈ heightClosure A) (many : S.Infinite)
    (price : Ω.DegreeLE D) {M ε : ℝ} (mp : 0 < M) (ep : 0 < ε) {δ : ℝ≥0} (dp : 0 < δ) :
    ∃ (n : ℕ) (t : ℝ≥0) (ν : Fin (n+1) ↪ OnePoint F) (x : Fin (n+1) → A),
      0 < t ∧ t ≤ δ ∧ m(Fin (n+1),t) = M ∧ (∀ i, ν i ∈ S) ∧
      (∀ i, ∃ c, HeightLE (x i) c) ∧ sampleCost Ω ν x t < D + ε := by
  let b := ‖Ω‖^2 - ε/M
  have below : b < ‖Ω‖^2 := sub_lt_self _ (by positivity)
  have member := heightClosure_subset A mem
  obtain ⟨r,rp,good⟩ := score_of_first_order (fun _ => first_order_contact member) below
  obtain ⟨n,t,ν,tp,small,eq,inside,each⟩ := sample_at_mass many mp (lt_min rp dp) good
  let y := fun i => Ω.fibre (ν i)
  have gap : sampleCost Ω ν y t < D + ε := by
    have low := Finset.sum_le_sum (s := Finset.univ) fun i _ => each i t
      (small.trans (min_le_left ..))
    have high := parabolicDegree_le_inner_hnFiltration ν (fun i => t • y i)
      (degreeLE_iff.mp price).1
    rw [parabolicDegree] at high
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,eq] at low
    simp only [localScore,Finset.sum_sub_distrib,← Finset.mul_sum _ _ (2:ℝ)] at low
    rw [sampleCost,eq]
    unfold b at low
    rw [mul_sub,mul_div_cancel₀ _ mp.ne'] at low
    unfold y at *
    linarith only [low,high,price.degree_le,ep]
  have cont : Continuous (fun x => sampleCost Ω ν x t) := by unfold sampleCost; fun_prop
  have all : y ∈ closure (Set.univ.pi fun _ => {u : A | ∃ d, HeightLE u d}) :=
    mem_closure_pi.mpr fun i _ => height_evaluation mem (ν i)
  obtain ⟨x,hx,near⟩ := ((mem_closure_iff_frequently.mp all).and_eventually
    ((cont.tendsto y).eventually_lt_const gap)).exists
  exact ⟨n,t,ν,x,tp,small.trans (min_le_right ..),eq,inside,fun i => hx i trivial,near⟩

theorem degree_of_sample_cost
    (samples : ∀ M ε : ℝ, 0 < M → 0 < ε →
      ∃ (n : ℕ) (t : ℝ≥0) (ν : Fin (n+1) ↪ OnePoint F) (x : Fin (n+1) → A),
        0 < t ∧ m(Fin (n+1),t) = M ∧ sampleCost Ω ν x t ≤ D + ε) :
    Ω.DegreeLE D := by
  have closed := isClosed_degreeLE A
  change (Ω,D) ∈ {p : LimitBundleFiltration A × ℝ | p.1.DegreeLE p.2}
  rw [← closed.closure_eq,Metric.mem_closure_iff]
  intro ε ep
  let M := (2*|D|+ε+1)/ε^2
  have mp : 0 < M := by unfold M; positivity
  obtain ⟨n,t,ν,x,pos,eq,cost⟩ := samples M (ε/2) mp (by positivity)
  let H := meanHNFiltration x ν t
  have le : H.degree + M/2 * dist Ω H ^ 2 ≤ D + ε/2 :=
    (eq ▸ (sample_cost_lower Ω ν x t pos).trans cost)
  refine ⟨(H,D+ε/2),degreeLE_iff.mpr ⟨finite_mean ..,
    (le_add_of_nonneg_right (by positivity)).trans le⟩,?_⟩
  rw [Prod.dist_eq,max_lt_iff]
  refine ⟨lt_of_pow_lt_pow_left₀ 2 ep.le ?_,by rw [Real.dist_eq,abs_lt]; constructor <;> linarith⟩
  refine lt_of_mul_lt_mul_left ?_ mp.le
  have id : M*ε^2 = 2*|D|+ε+1 := div_mul_cancel₀ _ (by positivity)
  linarith only [id,le,degree_nonneg H,le_abs_self D]

end JetGeometry
