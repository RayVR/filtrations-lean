import Mathlib

/-!
# Two polynomial identities over the Gaussian integers

Write t = X². A map of the form X(U(t)/V(t))² respects the
harmonic double cover if t U(t)⁴ − V(t)⁴ = (t−1) W(t)².
The parameters −1+2i and 3+2i give the two identities below.
-/
noncomputable section
namespace ArithmeticLine.Gaussian

variable {R : Type} [CommRing R] {b : R}

def u5 (b t : R) := t+b
def v5 (b t : R) := 1+b*t
def w5 (b t : R) := t^2-(4*b+2)*t+1

def u13 (b t : R) := t^3+(5*b-26)*t^2+(13-2*b)*t+b
def v13 (b t : R) := 1+(5*b-26)*t+(13-2*b)*t^2+b*t^3
def w13 (b t : R) :=
  t^6+1+(98-20*b)*(t^5+t)+(48*b-193)*(t^4+t^2)+(188-120*b)*t^3

theorem fifth (h : b^2 = -2*b-5) (t : R) :
    t*u5 b t^4-v5 b t^4 = (t-1)*w5 b t^2 := by
  have h₃ : b^3 = -b+10 := by linear_combination (b-2)*h
  have h₄ : b^4 = 12*b+5 := by linear_combination (b^2-2*b-1)*h
  unfold u5 v5 w5
  ring_nf
  simp only [h₄,h₃,h]
  ring

theorem thirteenth (h : b^2 = 6*b-13) (t : R) :
    t*u13 b t^4-v13 b t^4 = (t-1)*w13 b t^2 := by
  have h₃ : b^3 = 23*b-78 := by linear_combination (b+6)*h
  have h₄ : b^4 = 60*b-299 := by linear_combination (b^2+6*b+23)*h
  unfold u13 v13 w13
  ring_nf
  simp only [h₄,h₃,h]
  ring

end ArithmeticLine.Gaussian
