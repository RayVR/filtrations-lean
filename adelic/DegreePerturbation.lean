import QuadraticTest

/-!
# Perturbation by a single test flag

Adding a nonnegative multiple of a pairing gives a new support
point by cone addition. The opposite perturbation need not have
this property. It still gives a bound for nested choices.
-/

noncomputable section
open CatZeroCone CatZeroCone.Ultralimit Filter Topology RealFiltration
  MetricLattice Finset
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

variable {L : Type*} [CompleteMetricLattice L]
local notation "U" => (hyperfilter ℕ)
local notation "V" => Ultrapower (RealFiltration L)

variable {D : Set L} {g : ℕ → L → ℝ} {b : ℝ}
  {p : Ultrapower (RealFiltration L)}

/-- Change each degree by the pairing against the same test.
For the indicator of B this adds s times the rank of A ∩ B. -/
def perturb (g : ℕ → L → ℝ) (u : ℕ → RealFiltration L) (s : ℝ) (k : ℕ) (A : L) : ℝ :=
  g k A + s * ⟪indicator A,u k⟫

theorem perturb_flag (u : ℕ → RealFiltration L) (s : ℝ) (k : ℕ) {w : RealFiltration L} (h : w.IsFinite) :
    lovasz (perturb g u s k) w = lovasz (g k) w + s * ⟪w,u k⟫ := by
  rw [inner_eq_lovasz,← lovasz_const_mul,← h.lovasz_add]
  rfl

variable {u : ℕ → RealFiltration L} {z : Ultrapower (RealFiltration L)}

theorem positive_support (inh : D.Nonempty) (mem : p ∈ degreeSupport D g)
    (hu : Represents u z) (s : ℝ≥0) : p ∔ s • z ∈ degreeSupport D (perturb g u s) := by
  rw [degreeSupport_iff inh] at mem ⊢
  constructor
  · have me : (p ∔ s • z).mean = p.mean + s*z.mean := by
      simpa only [one_smul,NNReal.coe_one,one_mul] using weighted_mean p z 1 s
    rw [me]
    simpa only [perturb,inner_indicator_top] using!
      mem.1.add (hu.tendsto_mean.const_mul (s:ℝ))
  intro S ok c low
  let y : V := ofFamily U (fun k => indicator (S k))
  apply le_trans _ (inner_add_inner_le ..)
  rw [CatZeroCone.inner_smul_right,← sub_le_iff_le_add]
  apply le_of_forall_pos_le_add
  intro ε pos
  rw [← sub_le_iff_le_add]
  apply mem.2 S ok
  have lim := ((Layers.rep_indicator S).tendsto_inner hu).const_mul (s:ℝ)
  filter_upwards [low,lim.eventually_le_const (lt_add_of_pos_right _ pos)] with k hk le
  unfold perturb at hk
  linarith only [hk,le]

theorem support_on_flag (mem : p ∈ degreeSupport D g) (bot : ∀ k, g k ⊥ = 0)
    {R : ℕ} {w : ℕ → RealFiltration L} (hw : ∀ k, (w k).HasIntegerJumps R)
    (ok : ∀ k, (w k).StepsIn D) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ k in U, lovasz (g k) (w k) ≤ ⟪w k,p.out k⟫ + ε := by
  let δ := ε/(3*R+1)
  have hp : 0 < δ := by unfold δ; positivity
  have eq : δ*(3*R+1) = ε := div_mul_cancel₀ _ (by positivity)
  have diff := p.represents_out.tendsto_mean.sub mem.1
  rw [sub_self] at diff
  filter_upwards [mem.2 δ hp,diff.eventually_le_const hp] with k high near
  have le (j : ℕ) (_ : j ∈ range (2*R)) := high _ (ok k ((R:ℝ)-j))
  have total := sum_le_sum le
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at total
  rw [(hw k).lovasz_eq_sum (bot k),inner_eq_lovasz,
    (hw k).lovasz_eq_sum (inner_indicator_bot _),inner_indicator_top]
  linarith only [eq,hp,total,mul_le_mul_of_nonneg_left near (Nat.cast_nonneg (α := ℝ) R)]

theorem negative_test (mem : p ∈ degreeSupport D g) (bot : ∀ k, g k ⊥ = 0)
    (hu : Represents u z) (s : ℝ≥0) :
    FlagBound D (perturb g u (-s)) (dist p (s • z)^2) := by
  intro m hm R w hw ok ε pos
  let δ := ε/(4*m)
  have hp : 0 < δ := by unfold δ; positivity
  have eq : δ*(4*m) = ε := div_mul_cancel₀ _ (by positivity)
  have rep := hu.smul s
  have lim := ((p.represents_out.tendsto_dist rep).pow 2).const_mul ((m:ℝ)^2)
  filter_upwards [support_on_flag mem bot hw ok hp,
    lim.eventually_le_const (lt_add_of_pos_right _ (half_pos pos))] with k h near
  have sub := inner_sub_inner_le (w k) (p.out k) (s • u k)
  rw [CatZeroCone.inner_smul_right] at sub
  rw [perturb_flag _ _ _ (hw k).isFinite]
  linarith only [near,eq,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_left sub (Nat.cast_nonneg (α := ℝ) m),
    sq_nonneg (‖w k‖ - (m:ℝ)*dist (p.out k) (s • u k))]

end HeightGeometry
