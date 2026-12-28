import Lib.Analysis.Normed.MarkovKakutani

/-!
# Sharp additive prices from finite sums of inequalities

An element (x,c) of the monoid C requests a value at x of
at most c. All variables have upper and lower bounds.
The least upper bound at any element is attained. To find
it, combine the requests so the sum on the left is a positive
multiple of that element. Divide the total cost by the multiple.
-/

noncomputable section
open Set

namespace HeightGeometry.Prices

variable {G : Type*} [AddCommGroup G] (C : AddSubmonoid (G × ℝ))

/-- A price for every signed expression. -/
def Total : Prop := ∀ x : G, ∃ c : ℝ, (x,c) ∈ C

/-- No combination with zero left side has negative cost. -/
def Consistent : Prop := ∀ c : ℝ, (0,c) ∈ C → 0 ≤ c

/-- An additive valuation that meets all requests. -/
def Supports (φ : G →+ ℝ) : Prop := ∀ x c, (x,c) ∈ C → φ x ≤ c

variable {C}

theorem supports_iff (all : Total C) :
    (∃ φ : G →+ ℝ, Supports C φ) ↔ Consistent C := by
  constructor
  · rintro ⟨φ,h⟩ c hc
    simpa using h 0 c hc
  intro ok
  let R (a b : G) (c : ℝ) := (b-a,c) ∈ C
  have h : IsPriceList R := by
    refine ⟨?_,?_,?_,?_,fun a b => all (b-a),⟨0,?_⟩⟩
    · intro a b c p q ab bc
      unfold R at *
      rw [show c-a = (c-b)+(b-a) by abel]
      exact C.add_mem bc ab
    · intro a b p h y
      simpa only [R,add_sub_add_right_eq_sub] using h
    · intro a d e
      unfold R
      rw [add_right_comm a e d,sub_self]
      exact C.zero_mem
    · intro a
      simp only [R,zero_add,sub_self]
      exact ⟨C.zero_mem,C.zero_mem⟩
    intro c hc
    exact ok c (by simpa only [Set.mem_ofPred_eq,R,sub_zero] using hc)
  obtain ⟨v,⟨z,le⟩,plus⟩ := h.additiveValues_nonempty
  refine ⟨AddMonoidHom.mk' v plus,fun x c hx => ?_⟩
  change v x ≤ c
  simpa only [z,zero_add] using le 0 x c (by simpa only [R,sub_zero] using hx)

variable (C)

/-- All average costs of a positive multiple of x. -/
def averages (x : G) : Set ℝ :=
  {c | ∃ n : ℕ, 0 < n ∧ (n • x,(n:ℝ)*c) ∈ C}

/-- The only data in the formula are finite additions of the quoted costs. -/
def supportValue (x : G) : ℝ := sInf (averages C x)

variable {C} {φ : G →+ ℝ}

theorem Total.nonempty (all : Total C) (x : G) : (averages C x).Nonempty := by
  obtain ⟨c,hc⟩ := all x
  exact ⟨c,1,one_pos,by simpa using hc⟩

theorem Supports.lower (h : Supports C φ) (x : G) : φ x ∈ lowerBounds (averages C x) := by
  rintro c ⟨n,pos,hn⟩
  have le := h _ _ hn
  rw [map_nsmul,nsmul_eq_mul] at le
  exact le_of_mul_le_mul_left le (by positivity)

theorem Supports.le (h : Supports C φ) (all : Total C) (x : G) :
    φ x ≤ supportValue C x := le_csInf (all.nonempty x) (h.lower x)

/-- Add the lower bound v(x) ≥ b by charging -b for -x. -/
private def force (C : AddSubmonoid (G × ℝ)) (x : G) (b : ℝ) : AddSubmonoid (G × ℝ) where
  carrier := {z | ∃ n : ℕ, z + n • (x,b) ∈ C}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro u v ⟨n,hn⟩ ⟨m,hm⟩
    exact ⟨n+m,by rw [add_smul,add_add_add_comm]; exact C.add_mem hn hm⟩

theorem sharp (all : Total C) (ok : Consistent C) (x : G) :
    ∃ φ : G →+ ℝ, Supports C φ ∧ φ x = supportValue C x := by
  let b := supportValue C x
  have incl : C ≤ force C x b := fun z hz => ⟨0,by simpa using hz⟩
  have total : Total (force C x b) := by
    intro y
    obtain ⟨c,hc⟩ := all y
    exact ⟨c,incl hc⟩
  obtain ⟨v,hv⟩ := (supports_iff all).mpr ok
  have safe : Consistent (force C x b) := by
    rintro c ⟨n,hn⟩
    rcases Nat.eq_zero_or_pos n with rfl|pos
    · exact ok c (by simpa using hn)
    have mem : c/n+b ∈ averages C x := by
      refine ⟨n,pos,?_⟩
      rw [mul_add,mul_div_cancel₀ _ (by positivity)]
      simpa [Prod.smul_mk,nsmul_eq_mul] using hn
    have le : b ≤ c/n+b := csInf_le ⟨_,hv.lower x⟩ mem
    have nn : 0 ≤ c/(n:ℝ) := by linarith only [le]
    simpa using (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mp nn
  obtain ⟨ψ,hψ⟩ := (supports_iff total).mpr safe
  have good : Supports C ψ := fun y c hy => hψ y c (incl hy)
  refine ⟨ψ,good,le_antisymm (good.le all x) ?_⟩
  have h := hψ (-x) (-b) ⟨1,by simp; exact C.zero_mem⟩
  simpa only [map_neg,neg_le_neg_iff] using h

theorem certifies (all : Total C) (ok : Consistent C) (x : G) (b : ℝ) :
    (∀ φ : G →+ ℝ, Supports C φ → φ x ≤ b) ↔
    ∀ ε : ℝ, 0 < ε → ∃ c ∈ averages C x, c < b+ε := by
  constructor
  · intro le ε pos
    obtain ⟨φ,hφ,hit⟩ := sharp all ok x
    apply exists_lt_of_csInf_lt (all.nonempty x)
    exact lt_of_le_of_lt (hit.ge.trans (le φ hφ)) (lt_add_of_pos_right _ pos)
  intro test φ hφ
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨c,hc,small⟩ := test ε pos
  exact (hφ.lower x hc).trans small.le

end HeightGeometry.Prices
