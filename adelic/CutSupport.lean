import GreedyIntegral

/-!
# A supporting line for two opposite perturbations

Reflecting a direction preserves the integral of a symmetric
cut. Each greedy linear form therefore bounds the absolute
value of its evaluation.
-/

noncomputable section
open Finset MeasureTheory
namespace HeightGeometry.Cuts
variable {I : Type} [DecidableEq I] {c : Finset I → ℝ}
  (null : c ∅ = 0)
  (sub : ∀ a b, c (a ∪ b) + c (a ∩ b) ≤ c a + c b)
  (x y : I → ℝ)
local notation "up(" S "," x "," t ")" => (Finset.filter (fun i => t < x i) S)

variable [Fintype I] (zero : c univ = 0)
open Bases
local notation "lev(" c "," x ")" => (fun t : ℝ => c up(univ,x,t))
local notation "price(" c "," x ")" => (∫ t : ℝ, c up(univ,x,t))
local notation "at₀(" w "," x ")" => (fun t : ℝ => ∑ i : I, w i * jump (x i) t)
local notation "form(" w "," x ")" => (∑ i : I, w i * x i)

variable (sym : ∀ a, c aᶜ = c a)
local notation "sum₀(" x "," y "," s ")" => (fun i => x i + (s:ℝ) * y i)
local notation "g(" c "," x "," y "," s ")" =>
  (price(c,sum₀(x,y,s)) + price(c,sum₀(x,y,(-s))))

include sym in
theorem reflect : price(c,(-x)) = price(c,x) := by
  rw [← integral_neg_eq_self lev(c,(-x))]
  refine integral_congr_ae ?_
  have m : ∀ᵐ t : ℝ, ∀ i : I, t ≠ x i := ae_all_iff.mpr fun i => ae_iff.mpr (by simp)
  filter_upwards [m] with t h
  have e : up(univ,(-x),(-t)) = up(univ,x,t)ᶜ := by
    ext i
    simp only [mem_filter,mem_univ,true_and,Pi.neg_apply,neg_lt_neg_iff,mem_compl,not_lt]
    exact ⟨le_of_lt,fun l => lt_of_le_of_ne l (h i).symm⟩
  exact (congrArg c e).trans (sym _)

include null sub zero sym in
theorem support_line (s : ℝ) :
    ∃ a b : ℝ, price(c,sum₀(x,y,s)) = a + s*b ∧
      ∀ t : ℝ, |a+t*b| ≤ price(c,sum₀(x,y,t)) := by
  obtain ⟨w,e,h⟩ := support_form null sub sum₀(x,y,s) zero
  have r (u : I → ℝ) : |form(w,u)| ≤ price(c,u) := by
    have f := h (-u)
    rw [reflect u sym] at f
    simp only [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib] at f
    exact abs_le.mpr ⟨neg_le.mp f,h u⟩
  have k (t : ℝ) : form(w,sum₀(x,y,t)) = form(w,x) + t * form(w,y) := by
    simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    exact congrArg (_ + ·) (sum_congr rfl fun i _ => mul_left_comm ..)
  exact ⟨_,_,e.trans (k s),fun t => (k t) ▸ r sum₀(x,y,t)⟩

include null sub zero sym in
theorem pair_support (s : ℝ) :
    ∃ a b : ℝ, g(c,x,y,s) = a + s*b ∧
      (∀ t : ℝ, |a+t*b| ≤ g(c,x,y,t)) ∧ |a| + |b| ≤ g(c,x,y,1) := by
  obtain ⟨a,b,e,h⟩ := support_line null sub x y zero sym s
  obtain ⟨d,k,f,j⟩ := support_line null sub x y zero sym (-s)
  have ub (t : ℝ) : |(a+d) + t*(b-k)| ≤ g(c,x,y,t) := by
    rw [show (a+d) + t*(b-k) = (a+t*b) + (d+(-t)*k) by ring]
    exact (abs_add_le _ _).trans (add_le_add (h t) (j (-t)))
  refine ⟨a+d,b-k,by rw [e,f]; ring,ub,?_⟩
  have p := ub 1
  have q := ub (-1)
  rw [neg_neg,add_comm (price(c,sum₀(x,y,(-1))))] at q
  rcases abs_le.mp p with ⟨p₁,p₂⟩
  rcases abs_le.mp q with ⟨q₁,q₂⟩
  simp only [abs_eq_max_neg,max_def]
  split_ifs <;> linarith only [p₁,p₂,q₁,q₂]

end HeightGeometry.Cuts
