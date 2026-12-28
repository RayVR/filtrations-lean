import PrimorialJets

/-!
# Variation of a fourth mark over the primorial

The fourth coordinate t has the form 2 + r z. Every test
in a prescribed countable family sees the constant 2 at
every order. A further point detects the differential.
The strict lower bound for the rate of t - 2 is sharp.
-/

noncomputable section
open Hyperrat Filter Real TensorProduct
open scoped NNReal

namespace ArithmeticLine

/-- The relative differential of an element of the square
of an ideal vanishes modulo that ideal. -/
theorem differential_of_square {A : Type} [CommRing A] (B : Subring A)
    {I : Ideal A} {x : A} (h : x ∈ I^2) :
    (1 : A ⧸ I) ⊗ₜ[A] KaehlerDifferential.D B A x = 0 := by
  have kill {a : A} (ha : a ∈ I) (ω : KaehlerDifferential B A) :
      (1 : A ⧸ I) ⊗ₜ[A] (a • ω) = 0 := by
    rw [← TensorProduct.smul_tmul,Algebra.smul_def,mul_one,Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr ha,TensorProduct.zero_tmul]
  rw [pow_two] at h
  refine Submodule.mul_induction_on
    (C := fun y => (1 : A ⧸ I) ⊗ₜ[A] KaehlerDifferential.D B A y = 0) h ?_ ?_
  · intro a ha b hb
    rw [Derivation.leibniz,tmul_add,kill ha,kill hb,add_zero]
  intro a b ha hb
  rw [map_add,tmul_add,ha,hb,add_zero]

private theorem constant_shift {R : Type} [CommRing R] (S : Subring R) (I : Ideal R) (x : R) :
    (1 : R ⧸ I) ⊗ₜ[R] KaehlerDifferential.D S R (2+x) =
      (1 : R ⧸ I) ⊗ₜ[R] KaehlerDifferential.D S R x := by
  rw [map_add,one_add_one_eq_two.symm,map_add,Derivation.map_one_eq_zero,zero_add,zero_add]

variable {ι : Type} {U : Ultrafilter ι} {L : U.Scale} {r t : integers L}
local notation "A" => (integers L)
local notation "K" => (Hyperrat L)
local notation "B" => (lowIntegers L)

private theorem residue_two {M : Ideal A} (mx : M.IsMaximal)
    (test : ∃ y ∈ M, (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A y ≠ 0)
    (res : t-2 ∈ M) : t ∉ M ∧ t-1 ∉ M := by
  constructor
  · intro h
    have two : (2 : A) ∈ M := by simpa using M.sub_mem h res
    have eq := avoids_constants test ⟨2,by norm_num⟩ two
    exact two_ne_zero (congrArg Subtype.val eq : (2 : A) = 0)
  intro h
  have one := M.sub_mem h res
  rw [show t-1-(t-2) = 1 by ring] at one
  exact mx.isPrime.one_notMem one

private theorem moves {M : Ideal A}
    (move : (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A t ≠ 0) : t ∉ B := by
  intro h
  have zero : KaehlerDifferential.D B A t = 0 :=
    (KaehlerDifferential.D B A).map_algebraMap ⟨t,h⟩
  exact move (by rw [zero,tmul_zero])

private theorem product_log {r z : integers L} (nr : r ≠ 0) (nz : z ≠ 0) :
    log (growthRate ((2+r*z-2 : A) : K)) =
    log (growthRate (r : K)) + log (growthRate (z : K)) := by
  have pos {a : A} (ne : a ≠ 0) : 0 < growthRate (a : K) :=
    zero_lt_one.trans_le (one_le_growthRate_of_mem_integers a.2 (fun h => ne (Subtype.ext h)))
  rw [show 2+r*z-2 = r*z by ring,Subring.coe_mul,map_mul,NNReal.coe_mul,
    Real.log_mul (NNReal.coe_pos.mpr (pos nr)).ne' (NNReal.coe_pos.mpr (pos nz)).ne']

/-- A second-order congruence at one point increases the
necessary rate strictly above that of the primorial. -/
theorem variation_cost (sf : Squarefree r) (ne : t ≠ 2)
    (all : ∀ M : Ideal A, M.IsMaximal → r ∈ M →
      (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A r ≠ 0 → t-2 ∈ M)
    {M : Ideal A} (mx : M.IsMaximal) (mr : r ∈ M)
    (test : (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A r ≠ 0)
    (two : t-2 ∈ M^2) :
    log (growthRate (r : K)) < log (growthRate ((t-2 : A) : K)) :=
  joint_strict sf (sub_ne_zero.mpr ne)
    (fun I mi ir good => all I mi ir (parameter_nonzero mi ir sf good)) mx ⟨r,mr,test⟩ two

variable (L) in
/-- The rate can be arbitrarily close to the lower bound.
The fourth point stays distinct from zero and one at every
selected maximal ideal. -/
theorem four_marks :
    ∃ r : A, ↑(fun i => ((primorial ⌊L.val i⌋₊ : ℕ) : ℚ)) = (r : K).val ∧
    Squarefree r ∧ r ∉ B ∧
    let X := {M : Ideal A | M.IsMaximal ∧ r ∈ M ∧
      (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A r ≠ 0}
    X.Nonempty ∧
    ∀ J : ℕ → Ideal A, (∀ i, J i ∈ X) → ∀ ε : ℝ, 0 < ε →
    ∃ t : A, t ∉ B ∧ (∀ M ∈ X, t-2 ∈ M ∧ t ∉ M ∧ t-1 ∉ M) ∧
      (∀ i n : ℕ, t-2 ∈ (J i)^n ∧
        (1 : A ⧸ (J i)^n) ⊗ₜ[A] KaehlerDifferential.D B A t = 0) ∧
      (∃ M ∈ X, (1 : A ⧸ M) ⊗ₜ[A] KaehlerDifferential.D B A t ≠ 0) ∧
      log (growthRate (r : K)) < log (growthRate ((t-2 : A) : K)) ∧
      log (growthRate ((t-2 : A) : K)) ≤ log (growthRate (r : K)) + ε := by
  obtain ⟨r,rep,sf,big,nonempty,_,miss⟩ := primorial_jets L
  refine ⟨r,rep,sf,big,nonempty,fun J inside ε pos => ?_⟩
  obtain ⟨z,nz,zpos,zsmall,jets,N,hN,out⟩ := miss J inside ε pos
  let t := 2+r*z
  have diff : t-2 = r*z := by unfold t; ring
  have move : (1 : A ⧸ N) ⊗ₜ[A] KaehlerDifferential.D B A t ≠ 0 :=
    (constant_shift B N (r*z)).trans_ne
      (normal_product hN.1 ⟨r,hN.2.1,hN.2.2⟩ sf hN.2.1 out)
  have high := moves move
  have logs := product_log sf.ne_zero nz
  refine ⟨t,high,?_,?_,⟨N,hN,move⟩,logs.symm ▸ lt_add_of_pos_right _ zpos,?_⟩
  · intro M hM
    have res : t-2 ∈ M := by rw [diff]; exact M.mul_mem_right z hM.2.1
    exact ⟨res,residue_two hM.1 ⟨r,hM.2.1,hM.2.2⟩ res⟩
  · intro i n
    refine ⟨diff.symm ▸ ((J i)^n : Ideal A).mul_mem_left r (jets i n),
      (constant_shift B ((J i)^n) (r*z)).trans (differential_of_square B ?_)⟩
    rw [← pow_mul]
    exact ((J i)^(n*2) : Ideal A).mul_mem_left r (jets i (n*2))
  unfold t
  rw [logs]
  exact add_le_add_right zsmall _

end ArithmeticLine
