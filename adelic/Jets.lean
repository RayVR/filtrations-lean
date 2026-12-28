import Jacobson

/-!
# Finite orders at a maximal ideal

A squarefree element r in a maximal ideal M of a Bézout domain
acts as a local parameter. Each layer of the M-adic filtration
has a unique coefficient modulo M in the basis given by a power of r.
This does not imply that the filtration is separated.
-/

noncomputable section

namespace ArithmeticLine

section

variable {A : Type} [CommRing A] [IsBezout A]
variable {M : Ideal A} {r : A}

private theorem local_parameter (prime : M.IsPrime) (sf : Squarefree r) (hr : r ∈ M)
    {y : A} (hy : y ∈ M) : ∃ b ∉ M, r ∣ b*y := by
  obtain ⟨a,c,h⟩ := IsBezout.gcd_eq_sum r y
  have gm : IsBezout.gcd r y ∈ M := h ▸ M.add_mem (M.mul_mem_left a hr) (M.mul_mem_left c hy)
  obtain ⟨b,hb⟩ := IsBezout.gcd_dvd_left r y
  refine ⟨b,fun bm => squarefree_not_mem_sq prime sf ?_,?_⟩
  · have d := Ideal.mul_mem_mul gm bm
    rwa [← pow_two,← hb] at d
  rw [mul_comm, hb]
  exact mul_dvd_mul_right (IsBezout.gcd_dvd_right _ _) _

/-- Every element of the n-th power is divisible by the n-th
power of the parameter after localization at M. -/
theorem local_order (prime : M.IsPrime) (sf : Squarefree r) (hr : r ∈ M)
    (n : ℕ) {x : A} (hx : x ∈ M ^ n) : ∃ b ∉ M, r^n ∣ b*x := by
  induction n generalizing x with
  | zero => exact ⟨1,prime.one_notMem,by simp⟩
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on (C := fun y => ∃ b ∉ M, r^(n+1) ∣ b*y) hx ?_ ?_
    · intro u hu v hv
      obtain ⟨a,ha,da⟩ := ih hu
      obtain ⟨b,hb,db⟩ := local_parameter prime sf hr hv
      refine ⟨a*b,prime.mul_notMem ha hb,?_⟩
      rw [pow_succ,mul_mul_mul_comm]
      exact mul_dvd_mul da db
    intro x y hx hy
    obtain ⟨a,ha,da⟩ := hx
    obtain ⟨b,hb,db⟩ := hy
    refine ⟨a*b,prime.mul_notMem ha hb,?_⟩
    rw [mul_add,mul_comm a b,mul_assoc b a x,mul_comm b a,mul_assoc a b y]
    exact dvd_add (dvd_mul_of_dvd_right da b) (dvd_mul_of_dvd_right db a)

variable [IsDomain A]

/-- Each finite layer is free of rank one over the residue field.
The coefficient is unique modulo M. -/
theorem jet_coefficient (mx : M.IsMaximal) (sf : Squarefree r) (hr : r ∈ M)
    (n : ℕ) (x : A) (hx : x ∈ M ^ n) :
    ∃ c : A, ∀ d : A, x - d*r^n ∈ M^(n+1) ↔ d-c ∈ M := by
  have mp := mx.isPrime
  obtain ⟨b,hb,a,eq⟩ := local_order mp sf hr n hx
  obtain ⟨u,v,hv,inv⟩ := mx.exists_inv hb
  have first : x - u*a*r^n ∈ M^(n+1) := by
    have h : x - u*a*r^n = x*v := by
      calc x - u*a*r^n = x*(u*b+v) - u*(r^n*a) := by rw [inv]; ring
           _ = x*v := by rw [← eq]; ring
    rw [h,pow_succ]
    exact Ideal.mul_mem_mul hx hv
  refine ⟨u*a,fun d => ⟨fun hd => ?_, fun hd => ?_⟩⟩
  · have h : (d-u*a)*r^n ∈ M^(n+1) := by
      convert (M^(n+1) : Ideal A).sub_mem first hd using 1
      ring
    obtain ⟨t,ht,htd⟩ := local_order mp sf hr (n+1) h
    rw [pow_succ',← mul_assoc] at htd
    have dvd := (mul_dvd_mul_iff_right (pow_ne_zero n sf.ne_zero)).mp htd
    exact (mp.mem_or_mem (M.mem_of_dvd dvd hr)).resolve_left ht
  have h : (d-u*a)*r^n ∈ M^(n+1) := by
    rw [pow_succ']
    exact Ideal.mul_mem_mul hd (Ideal.pow_mem_pow hr _)
  convert (M^(n+1) : Ideal A).sub_mem first h using 1
  ring

end

end ArithmeticLine
