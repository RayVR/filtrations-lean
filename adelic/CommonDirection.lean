import JoinSegment

/-!
# Increment along any direction with linear value

Only the joint convexity of the value of a pair is needed.
The singleton value may be nonlinear away from the line.
-/

noncomputable section
open MetricLattice ValuedLattice Set
open HeightGeometry.Joins

namespace HeightGeometry.Columns
variable {E : Type} [AddCommGroup E] [Module ℝ E] {L : Type*} [Lattice L] [MetricLattice L]
  {f : E → L} {v : E} {c : ℝ}
  (conv : ConvexOn ℝ univ fun p : E × E => val (f p.1 ⊔ f p.2))
  (line : ∀ t : ℝ, val (f (t • v)) = t*c)
include conv line

theorem shift_pair (t : ℝ) (x y : E) :
    val (f (x+t • v) ⊔ f (y+t • v)) = val (f x ⊔ f y)+t*c := by
  refine conv.apply_add_eq_of_le_on_line (v := (t • v,t • v)) ?_ (x,y)
  intro r
  change val (f (r • t • v) ⊔ f (r • t • v)) ≤ _
  rw [sup_idem,smul_smul,line,mul_assoc]

theorem shift_value (t : ℝ) (x : E) : val (f (x+t • v)) = val (f x)+t*c := by
  simpa only [sup_idem] using shift_pair conv line t x x

/-- Change in the value when the image gains a translate. -/
def gain (f : E → L) (v x : E) (t : ℝ) := val (f x ⊔ f (x+t • v))-val (f x)

theorem double_gain (x : E) (t : ℝ) : gain f v x (t+t) = 2*gain f v x t := by
  have b := conv.2 (mem_univ (x,x)) (mem_univ (x,x+(t+t) • v))
    one_half_pos.le one_half_pos.le (add_halves 1)
  have eq : (1/2:ℝ) • (x,x)+(1/2:ℝ) • (x,x+(t+t) • v) = (x,x+t • v) := by
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd] <;> module
  rw [eq] at b
  dsimp only at b
  rw [sup_idem,smul_eq_mul,smul_eq_mul] at b
  have k := submodular (f x) (f (x+t • v)) (f (x+(t+t) • v))
  rw [add_smul,← add_assoc x,shift_value conv line,shift_pair conv line] at k
  unfold gain
  rw [add_smul,← add_assoc x] at b ⊢
  linarith only [b,k]

theorem gain_le (x y : E) (t : ℝ) : gain f v x t ≤ gain f v y t := by
  apply sub_nonpos.mp
  refine bounded_double (f := fun r => gain f v x r-gain f v y r)
    (C := 2*val (f x ⊔ f y)-val (f x)-val (f y)) ?_ ?_ t
  · intro r
    have a := submodular (f x) (f y) (f (x+r • v))
    have b := submodular (f y) (f (y+r • v)) (f (x+r • v))
    rw [shift_value conv line,shift_pair conv line,sup_comm (f y) (f x)] at b
    unfold gain
    linarith only [a,b]
  intro r
  rw [double_gain conv line,double_gain conv line,mul_sub]

theorem common_gain (x : E) : val (f x ⊔ f (x+v)) = val (f x)+val (f 0 ⊔ f v) := by
  have g := le_antisymm (gain_le conv line x 0 1) (gain_le conv line 0 x 1)
  have z := line 0
  simp only [zero_smul,zero_mul] at z
  simp only [gain,one_smul,zero_add,z,sub_zero] at g
  linarith only [g]

end HeightGeometry.Columns
