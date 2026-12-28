import DegreeApproximation
import LocalCriterion

/-!
# Measuring the degree by the loss in squared norm

Use only the fibres at the chosen points. The loss in squared
norm, times half the mass, bounds the degree of the resulting
mean. Under a scalar bound on local tests, there are samples of
any prescribed mass that cap this loss by the same allowance,
up to any positive error.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration CatZeroCone Filter Topology
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω P : LimitBundleFiltration A} {S : Set (OnePoint F)} {D : ℝ}

section
variable {J : Type} [Fintype J] (Ω : LimitBundleFiltration A) (ν : J ↪ OnePoint F)
  (t : ℝ≥0)
local notation "x" => (fun i => Ω.fibre (ν i))
local notation "H" => meanHNFiltration (x) ν t
local notation "m" => ((Fintype.card J : ℝ) * t)

/-- The cost of a sample uses only its common fibre norm, its
cardinality, the scale and the norm of the mean. -/
def normLoss : ℝ := (m) / 2 * (‖Ω‖^2 - ‖H‖^2)

variable [Nonempty J]

/-- The loss pays for the whole degree of the mean. -/
theorem norm_loss_lower (pos : 0 < t) : (H).DegreeLE (normLoss Ω ν t) := by
  refine (degreeLE_iff).mpr ⟨finite_mean ..,?_⟩
  have main := mean_square ν (x) pos
  simp only [norm_fibre,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,NNReal.coe_mul,
    NNReal.coe_natCast] at main
  have nn : 0 ≤ ∑ i, t * dist (Ω.fibre (ν i)) ((H).fibre (ν i))^2 := by positivity
  unfold normLoss
  linarith only [main,nn]

private theorem loss_cap {b ε : ℝ} (pos : 0 < t)
    (sharp : (m) * b = (m) * ‖Ω‖^2 - 2*ε)
    (near : ∀ i, t*b ≤ localScore Ω (ν i) t (Ω.fibre (ν i)))
    (bound : (∑ i, localParabolicDegree (ν i) (t • Ω.fibre (ν i)) Ω) ≤
      D + ‖Ω‖ * ‖hnFiltration ν (fun i => t • Ω.fibre (ν i))‖) :
    normLoss Ω ν t ≤ D + ε := by
  have mp : 0 < m := by positivity
  have eq : ‖hnFiltration ν (fun i => t • Ω.fibre (ν i))‖ = (m) * ‖H‖ := by
    unfold meanHNFiltration
    rw [CatZeroCone.norm_smul,NNReal.coe_inv,NNReal.coe_mul,NNReal.coe_natCast,
      mul_inv_cancel_left₀ mp.ne']
  have low := Finset.sum_le_sum (s := Finset.univ) fun i _ => near i
  simp only [localScore,norm_fibre,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at low
  rw [← Finset.mul_sum] at low
  rw [eq] at bound
  unfold normLoss
  linarith only [low,bound,sharp,mul_le_mul_of_nonneg_left (two_mul_le_add_sq ‖Ω‖ ‖H‖) mp.le]

end

/-- The mass and the upper bound on the scale can be specified
independently. The sample can avoid any prescribed finite set. -/
theorem small_loss_sample (member : Ω ∈ hnClosure A) (many : S.Infinite)
    (bound : ∀ {I : Type} [Fintype I] (ν : I ↪ OnePoint F), (∀ i, ν i ∈ S) →
      ∀ t : ℝ≥0, 0 < t → (∑ i, localParabolicDegree (ν i) (t • Ω.fibre (ν i)) Ω) ≤
        D + ‖Ω‖ * ‖hnFiltration ν (fun i => t • Ω.fibre (ν i))‖)
    {M ε : ℝ} (mp : 0 < M) (ep : 0 < ε) {δ : ℝ≥0} (dp : 0 < δ) :
    ∃ (n : ℕ) (t : ℝ≥0) (ν : Fin (n+1) ↪ OnePoint F), 0 < t ∧ t ≤ δ ∧
      (Fintype.card (Fin (n+1)) : ℝ) * t = M ∧ (∀ i, ν i ∈ S) ∧ normLoss Ω ν t ≤ D + ε := by
  let b := ‖Ω‖^2 - (2*ε)/M
  have below : b < ‖Ω‖^2 := sub_lt_self _ (by positivity)
  obtain ⟨r,rp,good⟩ := score_of_first_order (fun _ => first_order_contact member) below
  obtain ⟨n,t,ν,tp,small,eq,inside,each⟩ := sample_at_mass many mp (lt_min rp dp) good
  refine ⟨n,t,ν,tp,small.trans (min_le_right ..),eq,inside,?_⟩
  exact loss_cap Ω ν t (b := b) tp (by rw [eq]; unfold b; rw [mul_sub,mul_div_cancel₀ _ mp.ne'])
    (fun i => each i t (small.trans (min_le_left ..))) (bound ν inside t tp)

end JetGeometry
