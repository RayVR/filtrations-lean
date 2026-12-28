import Conormal
import Squarefree

/-!
# A first-order description of the squarefree support

Invert the nonzero members of a subring. For a nonzero element x
with squarefree support r, the contraction of (r) from that localization
is the intersection of certain maximal ideals through x. The test is
whether a function that vanishes there has nonzero differential there.
This test must allow functions other than x.
-/

noncomputable section

open KaehlerDifferential TensorProduct
namespace ArithmeticLine

variable {A : Type} [CommRing A] [IsDomain A] [IsBezout A] (B : Subring A)

/-- A prime over a squarefree element can separate a from its
principal ideal after inversion of all nonzero constants. -/
theorem separate_squarefree {r a : A} (sf : Squarefree r)
    (fail : ¬ ∃ b ∈ B, b ≠ 0 ∧ r ∣ b * a) :
    ∃ M : Ideal A, M.IsMaximal ∧ r ∈ M ∧ a ∉ M ∧
      ∀ b : B, algebraMap B A b ∈ M → b = 0 := by
  let S : Submonoid A :=
    { carrier := {z | ∃ b ∈ B, b ≠ 0 ∧ ∃ n : ℕ, b * a^n = z}
      one_mem' := ⟨1,one_mem _,one_ne_zero,0,by simp⟩
      mul_mem' := by
        rintro _ _ ⟨b,hb,bn,n,rfl⟩ ⟨c,hc,cn,m,rfl⟩
        exact ⟨_,B.mul_mem hb hc,mul_ne_zero bn cn,n+m,by rw [pow_add]; ring⟩ }
  have sep : Disjoint ((Ideal.span {r} : Ideal A) : Set A) (S : Set A) := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨b,hb,bn,n,rfl⟩
    apply fail
    refine ⟨b,hb,bn,(sf.dvd_pow_iff_dvd (Nat.succ_ne_zero n)).mp ?_⟩
    rw [mul_pow]
    exact (Ideal.mem_span_singleton.mp h).trans
      (mul_dvd_mul (dvd_pow_self _ (Nat.succ_ne_zero n)) (pow_dvd_pow _ n.le_succ))
  obtain ⟨M,prime,incl,disj⟩ := Ideal.exists_le_prime_disjoint _ _ sep
  have mr : r ∈ M := incl (Ideal.subset_span (by simp))
  refine ⟨M,squarefree_maximal prime sf mr,mr,?_,?_⟩
  · exact fun ha => Set.disjoint_left.mp disj ha
      ⟨1,one_mem _,one_ne_zero,1,by simp⟩
  intro b hb
  by_contra ne
  exact Set.disjoint_left.mp disj hb
    ⟨b,b.2,fun e => ne (Subtype.ext e),0,by simp; rfl⟩

variable [CharZero A]

/-- The ideal of the squarefree support, up to a constant
denominator, is determined by first-order tests on the residue fields. -/
theorem cotangent_support {x r a : A} (sf : Squarefree r) (divides : r ∣ x)
    (factor : ∀ d : A, d ∣ x → ∃ s t : A, s ∣ r ∧ t^2*s = d) :
    (∃ b ∈ B, b ≠ 0 ∧ r ∣ b * a) ↔
    ∀ M : Ideal A, M.IsMaximal → (∀ b : B, algebraMap B A b ∈ M → b = 0) →
      x ∈ M → (∃ y ∈ M, (1 : A ⧸ M) ⊗ₜ[A] D B A y ≠ 0) → a ∈ M := by
  constructor
  · rintro ⟨b,hb,ne,h⟩ M maximal disj hx ⟨y,hy,nz⟩
    have nsq := mt (conormal_test B maximal disj hy).mpr nz
    have mr := (squarefree_support sf factor maximal.isPrime hx).mpr ⟨y,hy,nsq⟩
    have out : b ∉ M := fun m => ne (congrArg Subtype.val (disj ⟨b,hb⟩ m))
    exact (maximal.isPrime.mem_or_mem (M.mem_of_dvd h mr)).resolve_left out
  intro all
  by_contra fail
  obtain ⟨M,maximal,mr,ma,disj⟩ := separate_squarefree B sf fail
  apply ma
  exact all M maximal disj (M.mem_of_dvd divides mr)
    ⟨r,mr,mt (conormal_test B maximal disj mr).mp (squarefree_not_mem_sq maximal.isPrime sf)⟩

end ArithmeticLine
