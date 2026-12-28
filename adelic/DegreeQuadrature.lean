import RankThreshold

/-!
# A bound with no flags among the variables

The subspaces at the different prices for rank are independent.
The integer m sets the mesh. The integer R sets the two cutoffs.
The term at the whole space removes the contribution below zero.
-/

noncomputable section
open CatZeroCone CatZeroCone.Ultralimit Filter Topology RealFiltration
  MetricLattice Finset
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

variable {L : Type*} [CompleteMetricLattice L]
local notation "U" => (hyperfilter ℕ)
local notation "V" => Ultrapower (RealFiltration L)

def RankBound (D : Set L) (g : ℕ → L → ℝ) (b : ℝ) : Prop :=
  ∀ m R : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in U, ∀ A : ℕ → L,
    (∀ j ∈ range (2*R), A j ∈ D) →
    (∑ j ∈ range (2*R), (2*m*g k (A j) - (2*((R:ℝ)-j)-1) * val (A j))) -
      2*m*R*g k ⊤ - (R:ℝ)^2*val (⊤ : L) ≤ (m:ℝ)^2*b + ε

variable {D : Set L} {g : ℕ → L → ℝ} {b : ℝ} {p : Ultrapower (RealFiltration L)}

private theorem stage_upper {G : L → ℝ} (x : RealFiltration L) (m R : ℕ) {δ : ℝ}
    (h : ∀ B ∈ D, G B ≤ ⟪indicator B,x⟫ + δ)
    (A : ℕ → L) (mem : ∀ j ∈ range (2*R), A j ∈ D) :
    (∑ j ∈ range (2*R), (2*m*G (A j) - (2*((R:ℝ)-j)-1) * val (A j))) -
      2*m*R*G ⊤ - (R:ℝ)^2*val (⊤ : L) ≤
      (m:ℝ)^2*‖x‖^2 + 2*m*R*(x.mean - G ⊤) + 4*m*R*δ := by
  let y := (m:ℝ≥0) • x
  have le (j : ℕ) (hj : j ∈ range (2*R)) :
       2*m*G (A j) - (2*((R:ℝ)-j)-1) * val (A j) ≤
       (2*⟪indicator (A j),y⟫ - (2*((R:ℝ)-j)-1) * val (A j)) + 2*m*δ := by
    unfold y
    rw [CatZeroCone.inner_smul_right,NNReal.coe_natCast]
    linarith only [mul_le_mul_of_nonneg_left (h _ (mem j hj)) (Nat.cast_nonneg (α := ℝ) m)]
  have total := sum_le_sum le
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at total
  have combined := total.trans (add_le_add_left (independent_bound y R A) _)
  unfold y at combined
  rw [CatZeroCone.norm_smul,mean_smul,NNReal.coe_natCast] at combined
  linarith only [combined]

theorem rank_bound_of_member (mem : p ∈ degreeSupport D g) (le : ‖p‖^2 ≤ b) :
    RankBound D g b := by
  intro m R hm ε he
  let δ := ε/(2*(4*m*R+1))
  have pos : 0 < δ := by unfold δ; positivity
  have small : 4*m*R*δ ≤ ε/2 := by
    have eq : δ*(2*(4*m*R+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  have t := ((p.represents_out.tendsto_norm.pow 2).const_mul ((m:ℝ)^2)).add
    ((p.represents_out.tendsto_mean.sub mem.1).const_mul (2*m*R:ℝ))
  rw [sub_self,mul_zero,add_zero] at t
  filter_upwards [mem.2 δ pos,t.eventually_le_const
    (lt_add_of_pos_right _ (half_pos he))] with k hk cap
  intro A hA
  apply (stage_upper (p.out k) m R hk A hA).trans
  linarith only [small,cap,mul_le_mul_of_nonneg_left le (sq_nonneg (m:ℝ))]

theorem RankBound.flag (h : RankBound D g b) (bot : ∀ k, g k ⊥ = 0)
    {m : ℕ} (hm : 0 < m) {R : ℕ} {w : ℕ → RealFiltration L}
    (hw : ∀ k, (w k).HasIntegerJumps R) (ok : ∀ k, (w k).StepsIn D)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ k in U, 2*m*lovasz (g k) (w k) - ‖w k‖^2 ≤ (m:ℝ)^2*b + ε := by
  filter_upwards [h m R hm ε pos] with k hk
  have bound := hk (fun j : ℕ => (w k).step (R-j)) (fun _ _ => ok k _)
  rw [sum_sub_distrib,← Finset.mul_sum] at bound
  rw [(hw k).lovasz_eq_sum (bot k),norm_steps (hw k)]
  linarith only [bound]

end HeightGeometry
