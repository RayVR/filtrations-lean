import DegreeQuadrature

/-!
# Quadratic tests from bounds on individual subspaces

Keep the bound on the jumps fixed. Round a large multiple so
that the degree does not decrease. The mesh error then tends to
zero. No bound on the number of steps at a stage is needed.
-/

noncomputable section
open CatZeroCone CatZeroCone.Ultralimit Filter Topology RealFiltration
  MetricLattice Finset
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

variable {L : Type*} [CompleteMetricLattice L]
local notation "U" => (hyperfilter ℕ)
local notation "V" => Ultrapower (RealFiltration L)

variable {D : Set L} {g : ℕ → L → ℝ} {b c : ℝ}
  {p : Ultrapower (RealFiltration L)} {z : ℕ → RealFiltration L} {a : ℕ → ℝ}

/-- The quadratic test restricted to nested choices. -/
def FlagBound (D : Set L) (g : ℕ → L → ℝ) (b : ℝ) : Prop :=
  ∀ {m : ℕ}, 0 < m → ∀ {R : ℕ} {w : ℕ → RealFiltration L},
    (∀ k, (w k).HasIntegerJumps R) → (∀ k, (w k).StepsIn D) → ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ k in U, 2*m*lovasz (g k) (w k) - ‖w k‖^2 ≤ (m:ℝ)^2*b + ε

theorem RankBound.nested (h : RankBound D g b) (bot : ∀ k, g k ⊥ = 0) :
    FlagBound D g b := by
  intro m hm R w hw ok ε pos
  exact h.flag bot hm hw ok pos

theorem FlagBound.evaluate (h : FlagBound D g b)
    (topD : ⊤ ∈ D) (botD : ⊥ ∈ D)
    (rep : Represents z p) {R : ℕ} (bd : ∀ k, (z k).IsBounded R)
    (fin : ∀ k, (z k).IsFinite) (steps : ∀ k, (z k).StepsIn D)
    (lim : Tendsto a U (𝓝 c)) (lb : ∀ᶠ k in U, a k ≤ lovasz (g k) (z k)) :
    2*c - ‖p‖^2 ≤ b := by
  let d := √(val (⊤ : L))
  have fixed (m : ℕ) (hm : 0 < m) : 2*c - (‖p‖ + d/m)^2 ≤ b := by
    let f k := (m:ℝ≥0) • z k
    have round (k : ℕ) : ∃ y : RealFiltration L, y.HasIntegerJumps (m*R) ∧
        y.StepsIn D ∧ lovasz (g k) (f k) ≤ lovasz (g k) y ∧ dist (f k) y ≤ d := by
      have cap : (f k).IsBounded (↑(m*R:ℕ) : ℝ) := by simpa using (bd k).smul (m:ℝ≥0)
      exact ((fin k).smul _).exists_hasIntegerJumps_lovasz_le cap
        ((steps k).smul topD botD _) (g k)
    choose w jumps ok pay close using round
    obtain ⟨rw,near⟩ := (rep.smul (m:ℝ≥0)).dist_ofFamily_le (y := w)
      (.of_forall close) (tendsto_const_nhds (x := d))
    let y := ofFamily U w
    have upper : ‖y‖ ≤ (m:ℝ)*‖p‖ + d := by
      have tri := dist_triangle y ((m:ℝ≥0) • p) 0
      rw [dist_comm y ((m:ℝ≥0) • p),← CatZeroCone.norm_def,← CatZeroCone.norm_def,CatZeroCone.norm_smul,
        NNReal.coe_natCast] at tri
      exact tri.trans ((add_le_add_left near _).trans_eq (add_comm ..))
    have main : 2*m*(m*c) - ‖y‖^2 ≤ (m:ℝ)^2*b := by
      apply le_of_forall_pos_le_add
      intro ε pos
      apply le_of_tendsto (((lim.const_mul (m:ℝ)).const_mul (2*m:ℝ)).sub (rw.tendsto_norm.pow 2))
      filter_upwards [lb,h hm jumps ok pos] with k low high
      have gain := pay k
      unfold f at gain
      rw [lovasz_smul,NNReal.coe_natCast] at gain
      exact (sub_le_sub (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left low (Nat.cast_nonneg m)).trans gain)
        (by positivity : (0:ℝ) ≤ 2*m)) le_rfl).trans high
    have sq := pow_le_pow_left₀ (CatZeroCone.norm_nonneg _) upper 2
    have pos : (0:ℝ) < m := by positivity
    have e : 2*m*(m*c) - (m*‖p‖+d)^2 ≤ (m:ℝ)^2*b := by linarith only [main,sq]
    field_simp
    linarith only [e]
  have small := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop d
  have t := ((small.const_add ‖p‖).pow 2).const_sub (2*c)
  rw [add_zero] at t
  exact le_of_tendsto t ((eventually_gt_atTop (0:ℕ)).mono fixed)

end HeightGeometry
