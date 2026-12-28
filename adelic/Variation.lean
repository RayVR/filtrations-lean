import FourMarks
import Simultaneous
import Sums

/-!
# What the arithmetic bounds add to the example with four marks

The ring argument in FourMarks does not use a height inequality.
Here the short basis theorem gives an actual nonzero velocity
and forces the full height onto contacts outside the chosen support.
-/

noncomputable section

open Hyperrat Filter Set Real TensorProduct
open scoped NNReal

namespace ArithmeticLine

variable {ι : Type} {U : Ultrafilter ι} {L : U.Scale}
local notation "A" => (integers L)
local notation "K" => (Hyperrat L)
local notation "B" => (lowIntegers L)
local notation "E" => (smallHeightField L)
variable {t r : integers L}

/-- The quotient rule transfers membership in I² to membership
of the velocity in I, for an arbitrary ideal I. -/
theorem velocity_mem {x v : integers L} {I : Ideal A} (nz : x ≠ 0)
    (rule : IsDivisibleLikeDeriv (x : Hyperrat L) (v : Hyperrat L)) (mem : x ∈ I^2) :
    v ∈ I := by
  have := integers_bezout L
  obtain ⟨d,hd,c,eq⟩ := square_factor mem
  have ne : (d : K) ≠ 0 := fun z => nz (by rw [eq,show d = 0 from Subtype.ext z,zero_mul,zero_mul])
  have h : (x : K) = (d : K)^2*c := by
    rw [eq,Subring.coe_mul,Subring.coe_mul,pow_two]
  have div := rule _ le_rfl _ d.2 _ c.2 h
  exact I.mem_of_dvd ⟨⟨_,div⟩,Subtype.ext (mul_div_cancel₀ (v : K) ne).symm⟩ hd

/-- The fourth coordinate admits a nonzero arithmetic velocity
short on its difference from 2 and on any further finite tuple.
Every order at the prescribed ideals misses this velocity as well. -/
theorem short_motion (high : t ∉ lowIntegers L)
    (J : ℕ → Ideal A) (jets : ∀ i n : ℕ, t-2 ∈ (J i)^n)
    {κ : Type} [Fintype κ] (y : κ → K) :
    let w : Option κ → K := fun j => j.elim ((t-2 : A) : K) y
    ∃ (δ : Derivation E K K) (v : A), ShortAt w (δ ∘ w) ∧
      δ t = v ∧ v ≠ 0 ∧ ∀ i n : ℕ, v ∈ (J i)^n := by
  let w : Option κ → K := fun j => j.elim ((t-2 : A) : K) y
  have two : (2 : A) ∈ B := by norm_num
  have nz := mt (differential_zero (t : K)).mp high
  obtain ⟨δ,s,move⟩ := detects_on w nz
  rw [Derivation.liftKaehlerDifferential_comp_D] at move
  have c : δ ((2 : A) : K) = 0 := δ.map_algebraMap ⟨_,two⟩
  have rule : IsDivisibleLikeDeriv ((t-2 : A) : K) (δ t) := by
    have d : δ ((t-2 : A) : K) = δ t := by
      change δ ((t : K) - ((2 : A) : K)) = δ t
      rw [map_sub,c,sub_zero]
    rw [← d]
    exact s.divisible none
  have ne : t-2 ≠ 0 := sub_ne_zero.mpr (fun eq => high (eq.symm ▸ two))
  let v : A := ⟨δ t,rule.mem le_rfl (t-2 : A).2⟩
  refine ⟨δ,v,s,rfl,fun e => move (congrArg Subtype.val e),fun i n => ?_⟩
  exact velocity_mem ne rule (by rw [← pow_mul]; exact jets i (n*2))

/-- Any cover of the selected contacts with zero or one outside
the prescribed squarefree support costs at least the log rate of t.
The hypotheses hold for each parameter in the four marks theorem. -/
theorem outside_bound (sf : Squarefree r) (high : t ∉ lowIntegers L)
    (avoid : ∀ M : Ideal A, M.IsMaximal → r ∈ M →
      (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A r ≠ 0 → t ∉ M ∧ t-1 ∉ M)
    {a : A} (na : a ≠ 0)
    (cover : ∀ M : Ideal A, M.IsMaximal → r ∉ M →
      (∃ y ∈ M, (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A y ≠ 0) →
      (t ∈ M ∨ t-1 ∈ M) → a ∈ M) :
    log (growthRate ((t-2 : A) : K)) ≤ log (growthRate (a : K)) := by
  let w : Option Unit → A := fun j => j.elim (1-t) (fun _ => t)
  have tn : t ≠ 0 := fun e => high (e.symm ▸ zero_mem B)
  have no : t ≠ 1 := fun e => high (e.symm ▸ one_mem B)
  have nw : ∀ i, w i ≠ 0 := by rintro (_|i); exact sub_ne_zero.mpr no.symm; exact tn
  have sum : ∑ j, w j = 1 := by simp [Fintype.sum_option,w]
  have gen : Ideal.span (Set.range w) = ⊤ := by
    rw [Ideal.eq_top_iff_one,← sum]
    exact Ideal.sum_mem _ fun i _ => Ideal.subset_span (mem_range_self i)
  have tr : Transcendental E (t : K) := fun alg => high (mem_smallHeightField_of_isAlgebraic alg)
  have free : AlgebraicIndependent E (fun i => (w (some i) : K) / ((1 : A) : K)) := by
    apply algebraicIndependent_unique_type_iff.mpr
    simpa [w] using tr
  have cov : ∀ M : Ideal A, M.IsMaximal → (∀ b : B, algebraMap B A b ∈ M → b = 0) →
      1 * ∏ i, w i ∈ M →
      (∃ y ∈ M, (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A y ≠ 0) → a ∈ M := by
    intro M mx _ mem test
    have contact : t ∈ M ∨ t-1 ∈ M := by
      simp only [one_mul,Fintype.prod_option,Fintype.prod_unique] at mem
      rcases mx.isPrime.mem_or_mem mem with first|second
      · exact Or.inr (by simpa [w] using M.neg_mem first)
      exact Or.inl second
    refine cover M mx ?_ test contact
    intro mr
    have av := avoid M mx mr (parameter_nonzero mx mr sf test)
    exact contact.elim av.1 av.2
  have le : growthRate (t : K) ≤ growthRate (a : K) :=
    (sum_cotangent_bound (k := E) le_rfl one_ne_zero nw sum gen free na cov).1 (some ())
  have big : 1 < growthRate (t : K) := by
    by_contra! h
    exact high (show (t : K) ∈ E from ⟨integers_le_smallDenominatorRing t.2,h⟩)
  have two : ((2 : A) : K) ∈ E := by change (2 : A) ∈ B; norm_num
  change log (growthRate ((t : K) - ((2 : A) : K))) ≤ _
  rw [growthRate.map_sub_eq_of_lt_left (two.2.trans_lt big)]
  exact Real.log_le_log (NNReal.coe_pos.mpr (zero_lt_one.trans big)) (NNReal.coe_le_coe.mpr le)

end ArithmeticLine
