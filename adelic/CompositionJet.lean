import OddPullback

/-!
# The leading coefficient of a composition at a fixed point

Compare the maps as functions on the projective line. Two rational
expressions that agree away from finitely many points and are regular
at zero have the same value there. This permits cancellation of
the common power of X before evaluation.
-/
noncomputable section
open Finset Polynomial

namespace ArithmeticLine.Harmonic

variable {F : Type} [Field F] {s k t l q : ℕ}

open Filter OnePoint ParabolicBundle

private theorem finite_poles {B : F[X]} (ok : B.eval 0 ≠ 0) :
    ∀ᶠ x : F in cofinite, B.eval x ≠ 0 := by
  have ne : B ≠ 0 := fun e => ok (by rw [e,eval_zero])
  rw [Filter.Eventually,mem_cofinite]
  simpa only [Set.compl_ofPred,not_not,IsRoot.def] using finite_setOfPred_isRoot ne

private theorem clear_substitution (A B P : F[X]) (ok : B.eval 0 ≠ 0) :
    ∃ U V : F[X], V.eval 0 ≠ 0 ∧
      ∀ x : F, B.eval x ≠ 0 → V.eval x ≠ 0 ∧
        P.eval (A.eval x/B.eval x) = U.eval x/V.eval x := by
  induction P using Polynomial.induction_on' with
  | monomial n a =>
    refine ⟨C a*A^n,B^n,by rw [eval_pow]; exact pow_ne_zero _ ok,fun x hx => ?_⟩
    rw [eval_monomial,eval_mul,eval_C,eval_pow,eval_pow,div_pow,mul_div_assoc]
    exact ⟨pow_ne_zero _ hx,rfl⟩
  | add P Q ih jh =>
    obtain ⟨U,V,v,h⟩ := ih
    obtain ⟨Y,Z,z,g⟩ := jh
    refine ⟨U*Z+Y*V,V*Z,by rw [eval_mul]; exact mul_ne_zero v z,fun x hx => ?_⟩
    obtain ⟨vn,e⟩ := h x hx
    obtain ⟨zn,f⟩ := g x hx
    rw [eval_add,e,f,eval_add,eval_mul,eval_mul,eval_mul]
    rw [mul_comm (Y.eval x) (V.eval x)]
    exact ⟨mul_ne_zero vn zn,div_add_div _ _ vn zn⟩

/-- The coefficient at order kℓ is the first coefficient of the outer
map times the k-th power of that of the inner map. -/
private theorem compose_at_zero {f g : OnePoint F → OnePoint F}
    {A B Y Z : F[X]} (hl : 0 < l) (b : B.eval 0 ≠ 0) (z : Z.eval 0 ≠ 0)
    (out : ∀ x : F, B.eval x ≠ 0 → f x = ((x^k*(A.eval x/B.eval x) : F) : OnePoint F))
    (inn : ∀ x : F, Z.eval x ≠ 0 → g x = ((x^l*(Y.eval x/Z.eval x) : F) : OnePoint F)) :
    ∃ P Q : F[X], Q.eval 0 ≠ 0 ∧
      P.eval 0/Q.eval 0 = A.eval 0/B.eval 0*(Y.eval 0/Z.eval 0)^k ∧
      ∀ᶠ x : F in cofinite, f (g x) = ((x^(l*k)*(P.eval x/Q.eval x) : F) : OnePoint F) := by
  obtain ⟨U,V,v,av⟩ := clear_substitution (X^l*Y) Z A z
  obtain ⟨M,N,n,bn⟩ := clear_substitution (X^l*Y) Z B z
  have aeq (x : F) (hx : Z.eval x ≠ 0) :
      A.eval (x^l*(Y.eval x/Z.eval x)) = U.eval x/V.eval x := by
    simpa only [eval_mul,eval_pow,eval_X,mul_div_assoc] using (av x hx).2
  have beq (x : F) (hx : Z.eval x ≠ 0) :
      B.eval (x^l*(Y.eval x/Z.eval x)) = M.eval x/N.eval x := by
    simpa only [eval_mul,eval_pow,eval_X,mul_div_assoc] using (bn x hx).2
  have a₀ := aeq 0 z
  have b₀ := beq 0 z
  rw [zero_pow hl.ne',zero_mul] at a₀ b₀
  have m : M.eval 0 ≠ 0 := fun e => b (by rw [b₀,e,zero_div])
  refine ⟨Y^k*(U*N),Z^k*(V*M),?_,?_,?_⟩
  · rw [eval_mul,eval_pow,eval_mul]
    exact mul_ne_zero (pow_ne_zero _ z) (mul_ne_zero v m)
  · rw [eval_mul,eval_mul,eval_pow,eval_mul,eval_mul,eval_pow,a₀,b₀,
      div_eq_mul_inv (_/_) (_/_),inv_div,div_mul_div_comm,div_pow,mul_comm (_/_),div_mul_div_comm]
  filter_upwards [finite_poles z,finite_poles m,finite_poles n] with x hx hm hn
  have nz : B.eval (x^l*(Y.eval x/Z.eval x)) ≠ 0 := by
    rw [beq x hx]
    exact div_ne_zero hm hn
  rw [inn x hx,out _ nz,aeq x hx,beq x hx,eval_mul,eval_mul,eval_pow,eval_mul,eval_mul,
    eval_pow,mul_pow,← pow_mul,div_eq_mul_inv (_/_) (_/_),inv_div,div_mul_div_comm,
    div_pow,mul_assoc,div_mul_div_comm]

/-- Agreement of the two compositions on an infinite set forces
equality of the leading coefficients. -/
theorem leading_commute {f g : OnePoint F → OnePoint F}
    {A B Y Z : F[X]} (hk : 0 < k) (hl : 0 < l) (b : B.eval 0 ≠ 0) (z : Z.eval 0 ≠ 0)
    (out : ∀ x : F, B.eval x ≠ 0 → f x = ((x^k*(A.eval x/B.eval x) : F) : OnePoint F))
    (inn : ∀ x : F, Z.eval x ≠ 0 → g x = ((x^l*(Y.eval x/Z.eval x) : F) : OnePoint F))
    (comm : ∃ᶠ x : F in cofinite, f (g x) = g (f x)) :
    A.eval 0/B.eval 0*(Y.eval 0/Z.eval 0)^k =
      Y.eval 0/Z.eval 0*(A.eval 0/B.eval 0)^l := by
  obtain ⟨P,Q,q,first,pq⟩ := compose_at_zero hl b z out inn
  obtain ⟨M,N,n,second,mn⟩ := compose_at_zero hk z b inn out
  have eq : ∃ᶠ x : F in cofinite, (P*N).eval x = (M*Q).eval x := by
    apply comm.mp
    filter_upwards [pq,mn,finite_poles q,finite_poles n,eventually_cofinite_ne 0]
      with x u v hq hn hx h
    rw [u,v,Nat.mul_comm k l] at h
    rw [eval_mul,eval_mul]
    exact (div_eq_div_iff hq hn).mp
      (mul_left_cancel₀ (pow_ne_zero _ hx) (OnePoint.coe_injective h))
  have same : P*N = M*Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    exact frequently_cofinite_iff_infinite.mp eq
  rw [← first,← second,div_eq_div_iff q n,← eval_mul,← eval_mul,same]

end ArithmeticLine.Harmonic
