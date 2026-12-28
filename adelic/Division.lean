import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Division of relative differentials

Suppose B maps bijectively onto the residue classes in A modulo b
after reduction modulo b in B. Then multiplication by b on the
relative differentials is invertible. The inverse divides a
representative after subtraction of a constant.
-/

noncomputable section

open Set Module

namespace ArithmeticLine

variable {A : Type} [CommRing A] (B : Subring A)

/-- A quotient modulo a constant defines a new derivation when
the choice of remainder is unique modulo that constant in B. -/
private theorem divide_derivation {b : A} (hb : b ∈ B)
    (sat : ∀ x : A, b * x ∈ B → x ∈ B)
    (cover : ∀ x : A, ∃ q : A, x - b * q ∈ B) :
    ∃ v : Derivation B A (KaehlerDifferential B A),
      ∀ x : A, b • v x = KaehlerDifferential.D B A x := by
  let d := KaehlerDifferential.D B A
  have c (x : A) (hx : x ∈ B) : d x = 0 := d.map_algebraMap ⟨x,hx⟩
  choose q hq using cover
  have value (x r : A) (hr : x - b * r ∈ B) : d (q x) = d r := by
    rw [← sub_eq_zero,← map_sub]
    exact c _ (sat _ (by
      rw [show b * (q x - r) = (x - b*r) - (x - b*q x) by ring]
      exact B.sub_mem hr (hq x)))
  have div (x : A) : b • d (q x) = d x := by
    have z := c _ (hq x)
    rw [map_sub,d.leibniz,c b hb,smul_zero,add_zero,sub_eq_zero] at z
    exact z.symm
  refine ⟨{ toFun := fun x => d (q x)
            map_add' := ?_
            map_smul' := ?_
            map_one_eq_zero' := ?_
            leibniz' := ?_ }, div⟩
  · intro x y
    rw [value (x+y) (q x+q y),map_add]
    rw [show x+y-b*(q x+q y) = (x-b*q x)+(y-b*q y) by ring]
    exact B.add_mem (hq x) (hq y)
  · intro a x
    change d (q ((a : A) * x)) = a • d (q x)
    rw [value _ ((a : A) * q x),d.leibniz,c _ a.2,smul_zero,add_zero]
    · rfl
    rw [show (a : A)*x-b*(a*q x) = (a : A)*(x-b*q x) by ring]
    exact B.mul_mem a.2 (hq x)
  · change d (q 1) = 0
    rw [value 1 0 (by simp),map_zero]
  · intro x y
    have hr : x*y - b*(x*q y+(y-b*q y)*q x) ∈ B := by
      rw [show x*y-b*(x*q y+(y-b*q y)*q x) = (x-b*q x)*(y-b*q y) by ring]
      exact B.mul_mem (hq x) (hq y)
    change d (q (x*y)) = x • d (q y) + y • d (q x)
    rw [value _ _ hr,map_add,d.leibniz,d.leibniz,c _ (hq y),smul_zero,add_zero,
      sub_smul,mul_smul,smul_comm b,div]
    abel

/-- A bijection of residue classes makes multiplication by b
invertible on the entire cotangent module, even in the presence of torsion. -/
theorem differential_division {b : A} (hb : b ∈ B)
    (sat : ∀ x : A, b * x ∈ B → x ∈ B)
    (cover : ∀ x : A, ∃ q : A, x - b * q ∈ B) :
    Function.Bijective (fun ω : KaehlerDifferential B A => b • ω) := by
  obtain ⟨v,hv⟩ := divide_derivation B hb sat cover
  let g := v.liftKaehlerDifferential
  have eq : (LinearMap.lsmul A _ b).comp g = LinearMap.id := by
    apply Derivation.liftKaehlerDifferential_unique
    apply Derivation.ext
    intro x
    change b • v.liftKaehlerDifferential (KaehlerDifferential.D B A x) =
      KaehlerDifferential.D B A x
    rw [Derivation.liftKaehlerDifferential_comp_D,hv]
  have inv (ω : KaehlerDifferential B A) : b • g ω = ω :=
    DFunLike.congr_fun eq ω
  exact Function.bijective_iff_has_inverse.mpr ⟨g,fun ω => by rw [map_smul,inv],inv⟩

end ArithmeticLine
