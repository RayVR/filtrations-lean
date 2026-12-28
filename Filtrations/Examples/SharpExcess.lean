import Filtrations.Information.Tension

/-!
# Sharpness of the fixed two-level construction

On the four-element Boolean lattice, the two atoms have rank two and the
top has rank three. The best cutoffs are 1/2 and 3/4. The prescribed
cutoffs 1/2 and 1 incur twice the optimal excess.
-/

noncomputable section

namespace Filtrations.SharpExcess

private def size (x : Bool × Bool) : ℝ :=
  match x with
  | (false, false) => 0
  | (true, true) => 3
  | _ => 2

def rank : Rank (Bool × Bool) where
  val := size
  zero := rfl
  strict := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    cases a <;> cases b <;> cases c <;> cases d <;>
      norm_num [lt_iff_le_not_le, Prod.le_def, Bool.le_iff_imp, size] at *
  submod := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      norm_num [Prod.sup_def, Prod.inf_def, Bool.sup_eq_bor, Bool.inf_eq_band, size]

def x : Bool × Bool := (true, false)
def y : Bool × Bool := (false, true)

theorem cost_lower (t : Bool × Bool) : 1 ≤ rank.cost x y t := by
  rcases t with ⟨a,b⟩
  cases a <;> cases b <;>
    norm_num [Rank.cost, Rank.residual, Rank.conditional, rank, x, y, size,
      Prod.sup_def, Bool.sup_eq_bor]

def optimum : Flag (Bool × Bool) :=
  (Flag.two x y (by norm_num : (0:ℝ) < 2/3)).dilate (3/4) (by norm_num)

theorem optimal_value : rank.excess x y optimum = 1/8 := by
  have hle : (2:ℝ)/3 ≤ 1 := by norm_num
  simp only [optimum, Rank.excess, Rank.square, Rank.pairing_dilate_left,
    Rank.pairing_dilate_right, Rank.pairing_two_self _ _ _ _ hle,
    Rank.pairing_two_right _ _ _ _ hle, Rank.pairing_two_left _ _ _ _ hle, Rank.pairing_single]
  norm_num [Rank.overlap, rank, x, y, size, Prod.sup_def, Bool.sup_eq_bor]

theorem optimality (C : Flag (Bool × Bool)) : rank.excess x y optimum ≤ rank.excess x y C := by
  rw [optimal_value]
  exact rank.excess_lower x y C fun _ _ _ => cost_lower _

theorem factor_two (t : Bool × Bool) :
    2 * rank.excess x y optimum ≤
      rank.excess x y (Flag.two t (x ⊔ y) (by norm_num : (0:ℝ) < 1/2)) := by
  rw [optimal_value, rank.excess_two]
  linarith [cost_lower t]

theorem factor_two_attained :
    2 * rank.excess x y optimum =
      rank.excess x y (Flag.two x (x ⊔ y) (by norm_num : (0:ℝ) < 1/2)) := by
  rw [optimal_value, rank.excess_two]
  norm_num [Rank.cost, Rank.residual, Rank.conditional, rank, x, y, size,
    Prod.sup_def, Bool.sup_eq_bor]

end Filtrations.SharpExcess
