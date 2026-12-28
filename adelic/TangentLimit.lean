import Lib.Valuation.AbsoluteValue.Hyperrat
import New.Vojta.TangentVectors.Defs

/-!
# Short vectors on rational germs

At a finite list of germs, impose the logarithmic lattice condition
on the whole vector at the terms. The condition allows one direction
of poles per prime. Each coordinate must also obey the growth bound
at infinity and the quotient rule for divisibility.

A change of vectors that kills finitely many low coordinates
preserves all three conditions. This lets the constants vary with
the size of the relations in the tangent theorem.
-/

noncomputable section

open Filter Topology Asymptotics NumberField Set Hyperrat MvPolynomial Size Module LogTangent
open scoped NNReal

namespace ArithmeticLine

variable {ι κ τ : Type} [Fintype κ] [Fintype τ] {U : Ultrafilter ι} {L : U.Scale}
    {y u v : κ → Hyperrat L}

/-- The logarithmic lattice is a joint condition at every prime.
The growth rate describes the archimedean bound after rescaling. -/
structure ShortAt (y u : κ → Hyperrat L) : Prop where
  growth (j : κ) : growthRate (u j) ≤ growthRate (y j)
  divisible (j : κ) : IsDivisibleLikeDeriv (y j) (u j)
  poles : ∀ᶠ i in U, point u i / point y i ∈ (logTangentNorm (point y i)).lattice

theorem ShortAt.zero (y : κ → Hyperrat L) : ShortAt y 0 := by
  refine ⟨fun _ => by simp, fun _ R _ n _ c _ _ => by simp, ?_⟩
  have h : ∀ᶠ i in U, ∀ j : κ, point (0 : κ → Hyperrat L) i j = 0 :=
    eventually_all.mpr fun _ => (eq_zero_iff coe_term).mp rfl
  filter_upwards [h] with i eq
  rw [show point (0 : κ → Hyperrat L) i = 0 from funext eq,
    show (0 : κ → ℚ) / point y i = 0 by ext; simp]
  exact zero_mem _

theorem ShortAt.sub (hu : ShortAt y u) (hv : ShortAt y v) : ShortAt y (u-v) := by
  refine ⟨fun j => growthRate.map_sub_le (hu.growth j) (hv.growth j), ?_, ?_⟩
  · intro j R le n hn c hc eq
    rw [Pi.sub_apply,sub_div]
    exact R.sub_mem (hu.divisible j R le n hn c hc eq) (hv.divisible j R le n hn c hc eq)
  have h : ∀ᶠ i in U, point (u-v) i = point u i - point v i := by
    simp only [funext_iff, eventually_all, point, Pi.sub_apply]
    exact fun j => (term_eq (by simp : ↑(term (u j) - term (v j)) = (u j - v j).1)).symm
  filter_upwards [hu.poles,hv.poles,h] with i a b eq
  rw [eq,show (point u i - point v i) / point y i =
    point u i / point y i - point v i / point y i by ext; simp [sub_div]]
  exact sub_mem a b

theorem ShortAt.scale (hu : ShortAt y u) {a : Hyperrat L}
    (ha : a ∈ integers L ⊓ growthRate.integer) : ShortAt y (a • u) := by
  refine ⟨?_,?_,?_⟩
  · intro j
    rw [Pi.smul_apply,smul_eq_mul,map_mul]
    exact mul_le_of_le_one_of_le ha.2 (hu.growth j)
  · intro j R le n hn c hc eq
    rw [Pi.smul_apply,smul_eq_mul,mul_div_assoc]
    exact R.mul_mem (le ha.1) (hu.divisible j R le n hn c hc eq)
  have h : ∀ᶠ i in U, point (a • u) i = term a i • point u i := by
    simp only [funext_iff,eventually_all,point,Pi.smul_apply,smul_eq_mul]
    exact fun j => (term_eq (coe_mul coe_term coe_term)).symm
  filter_upwards [hu.poles, (mem_integers_iff coe_term).mp ha.1, h] with i hi ai eq
  rw [eq,show term a i • point u i / point y i = term a i • (point u i / point y i) by
    ext j; simp only [Pi.div_apply, Pi.smul_apply, smul_eq_mul, mul_div_assoc]]
  exact (logTangentNorm (point y i)).smul_mem_lattice hi ai

theorem ShortAt.restrict (hu : ShortAt y u) (e : τ → κ) : ShortAt (y ∘ e) (u ∘ e) := by
  refine ⟨fun j => hu.growth (e j),fun j => hu.divisible (e j), ?_⟩
  filter_upwards [hu.poles] with i hi
  intro p
  exact (logTangentNorm_comp_le (x := point y i) (ξ := point u i / point y i) e).trans (hi p)

theorem ShortAt.low (hu : ShortAt y u) {j : κ} (hj : y j ∈ smallHeightField L) :
    u j ∈ smallHeightField L :=
  ⟨(hu.divisible j).mem integers_le_smallDenominatorRing hj.1, (hu.growth j).trans hj.2⟩

private theorem clear_two {a b : Hyperrat L}
    (ha : a ∈ smallHeightField L) (hb : b ∈ smallHeightField L) :
    ∃ d : Hyperrat L, d ≠ 0 ∧ d*a ∈ integers L ⊓ growthRate.integer ∧
      d*b ∈ integers L ⊓ growthRate.integer := by
  obtain ⟨m,hm,mn,ma⟩ := ha.1
  obtain ⟨n,hn,nn,nb⟩ := hb.1
  have ia : m*a ∈ integers L ⊓ growthRate.integer := ⟨ma,mul_mem hm.2 ha.2⟩
  have ib : n*b ∈ integers L ⊓ growthRate.integer := ⟨nb,mul_mem hn.2 hb.2⟩
  exact ⟨m*n,mul_ne_zero mn nn,by rw [mul_comm m n,mul_assoc]; exact mul_mem hn ia,
    by rw [mul_assoc]; exact mul_mem hm ib⟩

/-- Every fixed finite list of integral equations and their
derivatives can be tested on the terms. -/
theorem tangent_terms {g : ℕ} (h : u ∈ relationTangentSpace g y) :
    ∀ᶠ i in U, point u i ∈ relationTangentSpace g (point y i) := by
  simp only [mem_relationTangentSpace] at h ⊢
  refine (finite_setOf_polySizeLE (ι := κ) (g := g)).eventually_all.mpr ?_
  intro P small
  by_cases zero : aeval y P = 0
  · have ht := (eq_zero_iff (coe_derivAlong (fun j => coe_term (a := y j))
      (fun j => coe_term (a := u j)) P)).mp (h P small zero)
    exact ht.mono fun _ he _ => he
  have ht := (ne_zero_iff (coe_aeval (fun j => coe_term (a := y j)) P)).mp zero
  exact ht.mono fun _ he eq => (he eq).elim

/-- Coefficients of a linear test on a finite tuple. -/
theorem linear_coefficients {F : Type} [Field F] (f : (κ → F) →ₗ[F] F) :
    ∃ a : κ → F, ∀ w, f w = ∑ j, w j * a j := by
  let e := Pi.basisFun F κ
  refine ⟨fun j => f (e j),fun w => ?_⟩
  simpa only [e,map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul] using
    (congrArg f (e.sum_repr w)).symm

/-- Killing low integer coordinates does not reduce the span on the
subspace where those coordinates already vanish. The correction
clears both low denominators before subtraction. -/
theorem span_fixing {g : ℕ} {w : κ → Hyperrat L}
    (h : w ∈ Submodule.span (Hyperrat L) {u ∈ relationTangentSpace g y | ShortAt y u})
    (I : Finset κ) (low : ∀ j ∈ I, y j ∈ smallHeightField L)
    (hw : ∀ j ∈ I, w j = 0) :
    w ∈ Submodule.span (Hyperrat L) {u | u ∈ relationTangentSpace g y ∧
      ShortAt y u ∧ ∀ j ∈ I, u j = 0} := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using h
  | @insert i I _ ih =>
    have hI := ih (fun j hj => low j (Finset.mem_insert_of_mem hj))
      (fun j hj => hw j (Finset.mem_insert_of_mem hj))
    let S := {u | u ∈ relationTangentSpace g y ∧ ShortAt y u ∧ ∀ j ∈ I, u j = 0}
    let T := {u | u ∈ relationTangentSpace g y ∧ ShortAt y u ∧ ∀ j ∈ insert i I, u j = 0}
    by_cases none : ∀ u ∈ S, u i = 0
    · apply Submodule.span_mono (s := S) _ hI
      intro a ha
      refine ⟨ha.1,ha.2.1,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact none _ ha
      exact ha.2.2 j hj
    push Not at none
    obtain ⟨a,ha,ne⟩ := none
    have hi := low i (Finset.mem_insert_self ..)
    let P : (κ → Hyperrat L) →ₗ[Hyperrat L] (κ → Hyperrat L) :=
      a i • LinearMap.id - (LinearMap.proj i).smulRight a
    have acts (v : κ → Hyperrat L) : P v = a i • v - v i • a := rfl
    have keep : Submodule.span (Hyperrat L) S ≤
        (Submodule.span (Hyperrat L) T).comap P := by
      refine Submodule.span_le.mpr ?_
      intro v hv
      rw [SetLike.mem_coe,Submodule.mem_comap,acts]
      obtain ⟨d,nd,da,dv⟩ := clear_two (ha.2.1.low hi) (hv.2.1.low hi)
      suffices hz : d • (a i • v - v i • a) ∈ Submodule.span (Hyperrat L) T by
        simpa only [inv_smul_smul₀ nd] using
          (Submodule.span (Hyperrat L) T).smul_mem d⁻¹ hz
      rw [smul_sub,← mul_smul,← mul_smul]
      apply Submodule.subset_span
      exact ⟨sub_mem ((relationTangentSpace g y).smul_mem _ hv.1)
          ((relationTangentSpace g y).smul_mem _ ha.1),
        (hv.2.1.scale da).sub (ha.2.1.scale dv),
        by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl|hj
          · simp [mul_comm,mul_left_comm]
          simp [ha.2.2 j hj,hv.2.2 j hj]⟩
    have member : P w ∈ Submodule.span (Hyperrat L) T := keep hI
    rw [acts,hw i (Finset.mem_insert_self ..),zero_smul,sub_zero] at member
    simpa only [inv_smul_smul₀ ne] using
      (Submodule.span (Hyperrat L) T).smul_mem (a i)⁻¹ member

end ArithmeticLine
