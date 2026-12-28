import NormalLines
import VarianceLine

/-!
# The exact two-column rank in any common frame

The Sylvester inequalities, convexity, and singleton formula
determine this rank. The proof needs no invariance under
rotations and no passage to a generalized limit.
-/

noncomputable section
open Matrix Discrete Discrete.PartitionProfile Real Set Filter Topology
open scoped NNReal

namespace HeightGeometry.Edge

variable {O : Type} [CommRing O] (N : Gaussian.GaussianRank O)
open Gaussian

variable (g : LocalPerm)
local notation "V" => ((Site →₀ ℝ) × ℝ)
local notation "J" => (Unit ⊕ Unit)

open MeasureTheory Lines
variable (ξ η : Site →₀ ℝ) {a b : ℝ}

open ProbabilityTheory
local notation "q" => qdiff ξ η
local notation "A" => (siteVariance ξ/2-(q:ℝ)/2)
local notation "B" => (siteVariance η/2)
local notation "γ" => gaussianReal 0 q

theorem overlap_formula (u v : ℝ) :
    overlap N g (ξ,u) (η,v) = common q A B u v := by
  have h : (fun s t => overlap N g (ξ,s) (η,t)) = common q A B := by
    apply determine (pair_bounds N g ξ η) (common_bounded _ _ _)
    intro a b ha hb sum s
    rw [common_lines _ _ _ ha hb sum]
    change (∫ r, sectionValue N g ξ η a b s r) = _
    rw [section_integral N g ξ η ha hb sum,laplace]
    change exp (s+siteVariance (a • ξ+b • η)/2)/(a*b) = _
    rw [quadratic ξ η sum]
    change _ = exp (s+a*(siteVariance ξ/2-siteVariance (ξ-η)/2)+
      b*(siteVariance η/2)+siteVariance (ξ-η)*a^2/2)/(a*b)
    rw [show b=1-a by linarith only [sum]]
    ring_nf
  exact congrFun (congrFun h u) v

/-- Only the variance of the difference is needed in the normal integral. -/
theorem pair_formula (u v : ℝ) :
    joinC N g (ξ,u) (η,v) = ∫ z, max (exp (u+A+z)) (exp (v+B)) ∂γ := by
  have int : Integrable (fun z => exp (u+A+z)) γ := by
    simpa only [one_mul] using normal_exp_int q (u+A) 1
  have expX : (∫ z, exp (u+A+z) ∂γ) = laplace (ξ,u) := by
    have e := exp_eval q (u+A) 1
    simp only [one_mul,one_pow,mul_one] at e
    rw [e,show u+A+(q:ℝ)/2 = u+siteVariance ξ/2 by ring]
    rfl
  have expY : (∫ _ : ℝ, exp (v+B) ∂γ) = laplace (η,v) := by
    rw [integral_const,probReal_univ,one_smul]
    rfl
  have cut := overlap_formula N g ξ η u v
  unfold overlap common at cut
  have eq (z : ℝ) : max (exp (u+A+z)) (exp (v+B)) =
      exp (u+A+z)+exp (v+B)-min (exp (u+A+z)) (exp (v+B)) := by
    linarith only [min_add_max (exp (u+A+z)) (exp (v+B))]
  simp_rw [eq]
  rw [integral_sub (f := fun z => exp (u+A+z)+exp (v+B)) (int.add (integrable_const _)) (common_int q A B u v),
    integral_add int (integrable_const _),expX,expY]
  linarith only [cut]

/-- The scalar law with the second profile zero. -/
theorem against_zero (u v : ℝ) :
    joinC N g (ξ,u) (0,v) =
      ∫ z, max (exp (u+z)) (exp v) ∂gaussianReal 0 ⟨siteVariance ξ,siteVariance_nonneg⟩ := by
  have eq : qdiff ξ 0 = ⟨siteVariance ξ,siteVariance_nonneg⟩ := by
    apply NNReal.eq
    change siteVariance (ξ-0) = _
    rw [sub_zero]
    rfl
  have val : (qdiff ξ 0:ℝ) = siteVariance ξ := by
    change siteVariance (ξ-0) = _
    rw [sub_zero]
  have z : siteVariance 0 = 0 := by simp [siteVariance]
  simp only [pair_formula,val,z,sub_self,zero_div,add_zero]
  rw [eq]

end HeightGeometry.Edge
