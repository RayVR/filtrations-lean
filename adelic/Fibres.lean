import Jets
import Radical

/-!
# Which maximal ideals have a nonzero normal differential?

At any maximal ideal the powers of the maximal ideal have
one-dimensional successive quotients. The relative differential
detects the first quotient exactly when the residue map preserves
the low integers. This condition can be read without differentials.
-/

noncomputable section

open Hyperrat Filter TensorProduct UniqueFactorizationMonoid

namespace ArithmeticLine

variable {ι : Type} {U : Ultrafilter ι} {L : U.Scale}
local notation "A" => (integers L)
local notation "B" => (lowIntegers L)
local notation "K" => (Hyperrat L)

variable {M : Ideal (integers L)}

/-- Every maximal ideal contains a nonzero integer germ. -/
theorem nonzero_member (mx : M.IsMaximal) : ∃ x ∈ M, x ≠ (0 : A) := by
  by_cases h : (2 : A) ∈ M
  · exact ⟨2,h,by norm_num⟩
  obtain ⟨a,c,hc,eq⟩ := mx.exists_inv h
  refine ⟨c,hc,?_⟩
  intro z
  have hd : (2 : A) ∣ 1 := ⟨a,by rw [mul_comm,← eq,z,add_zero]⟩
  have cast (p : ℕ) : ↑(fun _ : ι => ((p : ℤ) : ℚ)) = ((p : A) : K).val := by simp
  have two : ↑(fun _ : ι => ((2 : ℤ) : ℚ)) = ((2 : A) : K).val := by
    simpa using cast 2
  have one : ↑(fun _ : ι => ((1 : ℤ) : ℚ)) = ((1 : A) : K).val := by
    simp only [Int.cast_one]; rfl
  obtain ⟨_,bad⟩ := ((integer_dvd_iff (m := fun _ => 2) (n := fun _ => 1) two one).mp hd).exists
  norm_num at bad

/-- The radical of any nonzero member is a local parameter. -/
theorem maximal_parameter (mx : M.IsMaximal) :
    ∃ r ∈ M, Squarefree r ∧ ∀ (n : ℕ) (x : A), x ∈ M ^ n →
      ∃ c : A, ∀ d : A, x - d*r^n ∈ M^(n+1) ↔ d-c ∈ M := by
  have := integers_bezout L
  obtain ⟨x,hx,ne⟩ := nonzero_member mx
  obtain ⟨m,hm : ↑(fun i => (m i : ℚ)) = (x : K).val⟩ := x.2
  obtain ⟨r,hr⟩ := radical_germ hm ne
  have sr := integer_squarefree (n := fun i => radical (m i)) hr
    (.of_forall fun _ => squarefree_radical)
  have mr := radical_mem_maximal hm ne hr mx hx
  exact ⟨r,mr,sr,jet_coefficient mx sr mr⟩

/-- A maximal ideal passes the normal differential test if and
only if it contains no nonzero low integer. -/
theorem normal_iff (mx : M.IsMaximal) :
    (∃ y ∈ M, (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A y ≠ 0) ↔
      ∀ b : B, algebraMap B A b ∈ M → b = 0 := by
  refine ⟨avoids_constants,fun disj => ?_⟩
  have := integers_bezout L
  obtain ⟨r,mr,sr,_⟩ := maximal_parameter mx
  exact ⟨r,mr,mt (conormal_test B mx disj mr).mp (squarefree_not_mem_sq mx.isPrime sr)⟩

/-- The integral support formula without a differential test.
The maximal ideals belong to the original integer ring. -/
theorem support_without_forms {x r : integers L} {n : ι → ℤ}
    (hn : ↑(fun i => (n i : ℚ)) = (x : Hyperrat L).val)
    (ne : x ≠ 0) (hr : ↑(fun i => ((radical (n i) : ℤ) : ℚ)) = (r : Hyperrat L).val)
    (a : A) :
    (∃ b ∈ B, b ≠ 0 ∧ r ∣ b * a) ↔
    ∀ M : Ideal A, M.IsMaximal → (∀ b : B, algebraMap B A b ∈ M → b = 0) →
      x ∈ M → a ∈ M := by
  have := integers_bezout L
  constructor
  · rintro ⟨b,hb,bn,d⟩ M mx disj hx
    have mr := radical_mem_maximal hn ne hr mx hx
    exact (mx.isPrime.mem_or_mem (M.mem_of_dvd d mr)).resolve_left
      (fun bm => bn (congrArg Subtype.val (disj ⟨b,hb⟩ bm)))
  intro all
  by_contra fail
  have sf := integer_squarefree (n := fun i => radical (n i)) hr
    (.of_forall fun _ => squarefree_radical)
  obtain ⟨M,mx,mr,ma,disj⟩ := separate_squarefree B sf fail
  have dx := (integer_dvd_iff (m := fun i => radical (n i)) hr hn).mpr
    (.of_forall fun _ => radical_dvd_self)
  exact ma (all M mx disj (M.mem_of_dvd dx mr))

end ArithmeticLine
