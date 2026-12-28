import Mathlib.RingTheory.Bezout
import Mathlib.RingTheory.Radical.Basic
import Mathlib.Tactic.Ring

/-!
# Squarefree divisors and the conormal space

In a Bézout domain a prime ideal over a squarefree element is
maximal. The class of that element in the conormal space is nonzero.
The converse below requires square decomposition for the divisors
of the given element. It does not require unique factorization.
-/

noncomputable section

namespace ArithmeticLine

variable {A : Type} [CommRing A] [IsBezout A]

private theorem gcd_mem {M : Ideal A} {x y : A} (hx : x ∈ M) (hy : y ∈ M) :
    IsBezout.gcd x y ∈ M := by
  obtain ⟨a,b,eq⟩ := IsBezout.gcd_eq_sum x y
  rw [← eq]
  exact M.add_mem (M.mul_mem_left a hx) (M.mul_mem_left b hy)

/-- In a Bézout domain, membership in the square of an ideal
gives a square divisor with its root in the ideal. -/
theorem square_factor {M : Ideal A} {x : A} (mem : x ∈ M ^ 2) :
    ∃ d ∈ M, d * d ∣ x := by
  rw [pow_two] at mem
  refine Submodule.mul_induction_on (C := fun y => ∃ d ∈ M, d * d ∣ y) mem ?_ ?_
  · intro x hx y hy
    exact ⟨_,gcd_mem hx hy,mul_dvd_mul (IsBezout.gcd_dvd_left x y)
      (IsBezout.gcd_dvd_right x y)⟩
  · intro x y hx hy
    obtain ⟨u,hu,a⟩ := hx
    obtain ⟨v,hv,b⟩ := hy
    have f := IsBezout.gcd_dvd_left u v
    have g := IsBezout.gcd_dvd_right u v
    exact ⟨_,gcd_mem hu hv,dvd_add ((mul_dvd_mul f f).trans a) ((mul_dvd_mul g g).trans b)⟩

/-- A squarefree element has nonzero class modulo the square of
each proper prime ideal that contains it. -/
theorem squarefree_not_mem_sq {M : Ideal A} (prime : M.IsPrime)
    {r : A} (sf : Squarefree r) : r ∉ M ^ 2 := by
  intro mem
  obtain ⟨d,hd,h⟩ := square_factor mem
  exact prime.one_notMem (M.mem_of_dvd (sf d h).dvd hd)

variable [IsDomain A]

/-- A prime over a squarefree element is maximal, since modulo
that element each x satisfies x = b x² for some b. -/
theorem squarefree_maximal {M : Ideal A} (prime : M.IsPrime)
    {r : A} (sf : Squarefree r) (mr : r ∈ M) : M.IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨prime.one_notMem,?_⟩
  intro J x incl outside inside
  have sq := Squarefree.squarefree_of_dvd (IsBezout.gcd_dvd_left r (x^2)) sf
  obtain ⟨c,hc⟩ := (sq.dvd_pow_iff_dvd two_ne_zero).mp (IsBezout.gcd_dvd_right r (x^2))
  obtain ⟨a,b,eq⟩ := IsBezout.gcd_eq_sum r (x^2)
  rw [← eq] at hc
  have mem : x * (1 - c*b*x) ∈ M := by
    rw [show x * (1 - c*b*x) = c*a*r by
      calc x * (1 - c*b*x) = x - c*b*x^2 := by ring
           _ = c*a*r := sub_eq_iff_eq_add.mpr (hc.trans (by ring))]
    exact M.mul_mem_left _ mr
  have h := incl ((prime.mem_or_mem mem).resolve_left outside)
  simpa using J.add_mem h (J.mul_mem_left (c*b) inside)

omit [IsDomain A] in
/-- Suppose r is squarefree and every divisor of x is a square
times a divisor of r. At a prime over x, membership of r is
equivalent to a nonzero conormal space. -/
theorem squarefree_support {x r : A} (sf : Squarefree r)
    (factor : ∀ d : A, d ∣ x → ∃ s t : A, s ∣ r ∧ t^2*s = d)
    {M : Ideal A} (prime : M.IsPrime) (hx : x ∈ M) :
    r ∈ M ↔ ∃ y ∈ M, y ∉ M ^ 2 := by
  refine ⟨fun hr => ⟨r,hr,squarefree_not_mem_sq prime sf⟩,?_⟩
  rintro ⟨y,hy,ny⟩
  obtain ⟨s,t,ds,eq⟩ := factor _ (IsBezout.gcd_dvd_left x y)
  have h := gcd_mem hx hy
  rw [← eq] at h
  rcases prime.mem_or_mem h with ht|hs
  · have mt := prime.mem_of_pow_mem 2 ht
    have d : t*t ∣ y := by
      apply dvd_trans _ (IsBezout.gcd_dvd_right x y)
      rw [← eq,pow_two]
      exact dvd_mul_right _ _
    exact (ny ((M ^ 2).mem_of_dvd d (by rw [pow_two]; exact Ideal.mul_mem_mul mt mt))).elim
  exact M.mem_of_dvd ds hs

end ArithmeticLine
