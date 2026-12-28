import Mathlib

/-!
# The logarithmic index from one marked metric space

A fixed auxiliary quotient of size 2^r gives a nonzero
reference direction. If x is a refinement of that
observation, its pairing with the reference is the
squared length of the reference.
-/

noncomputable section
namespace HeightGeometry.Marks

def reading {L : Type*} [Dist L] (o x : L) : ℝ :=
  Real.log 2 / (Real.cos (Real.pi * dist o x)) ^ 2 - Real.log 2

theorem from_cosine {L : Type*} [Dist L] (o x : L)
    {r a : ℝ} (rp : 0 < r) (ap : 0 ≤ a)
    (eq : r * Real.log 2 = √(r * Real.log 2) * √(a + r * Real.log 2) *
      Real.cos (Real.pi * dist o x)) : reading o x = a / r := by
  let u := r * Real.log 2
  let c := Real.cos (Real.pi * dist o x)
  have up : 0 < u := mul_pos rp (Real.log_pos (by norm_num))
  have xp : 0 < a + u := by positivity
  have e : u = √u * √(a+u) * c := eq
  have ne : c ≠ 0 := fun z => up.ne' (e.trans (by rw [z,mul_zero]))
  have sq := congrArg (fun t : ℝ => t^2) e
  rw [mul_pow (√u * √(a+u)) c,mul_pow (√u) (√(a+u)),Real.sq_sqrt up.le,Real.sq_sqrt xp.le] at sq
  have lin : u = (a+u) * c^2 := mul_left_cancel₀ up.ne' (by rw [← mul_assoc u (a+u),← sq, pow_two])
  change Real.log 2 / c^2 - Real.log 2 = a/r
  apply (eq_div_iff rp.ne').mpr
  rw [sub_mul,div_mul_eq_mul_div,mul_comm (Real.log 2)]
  change u / c^2 - u = a
  rw [(div_eq_iff (pow_ne_zero 2 ne)).mpr lin,add_sub_cancel_right]

end HeightGeometry.Marks
