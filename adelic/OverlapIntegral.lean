import LineShift
import LineDerivative

/-!
# Integrals of the overlap on lines of negative slope

The weighted mean of the two labels selects the value
of the integral. Only singleton ranks enter the formula.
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


theorem section_limit (ha : 0 < a) (hb : 0 < b) (sum : a+b=1) :
    Tendsto (fun s => ∫ r, sectionValue N g ξ η a b s r) atBot (𝓝 0) := by
  let c := a*(siteVariance ξ/2)+b*(siteVariance η/2)
  let w (s : ℝ) := exp (s+c)/(a*b)
  have lim : Tendsto w atBot (𝓝 0) := by
    simpa only [zero_div] using!
      (Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right atBot c tendsto_id)).div_const
        (a*b)
  refine squeeze_zero (fun s => integral_nonneg fun r => (section_bound N g ξ η a b s r).1)
    (fun s => ?_) lim
  refine (integral_mono (section_int N g ξ η ha hb s)
    (peak_int ha hb (s+siteVariance ξ/2) (s+siteVariance η/2))
    (fun r => (section_bound N g ξ η a b s r).2)).trans ?_
  rw [peak_value ha hb sum]
  have e : a*(s+siteVariance ξ/2)+b*(s+siteVariance η/2) = s+c := by
    unfold c
    linarith only [congrArg (· * s) sum]
  rw [e]

theorem section_integral (ha : 0 < a) (hb : 0 < b) (sum : a+b=1) (s : ℝ) :
    (∫ r, sectionValue N g ξ η a b s r) = laplace (a • ξ+b • η,s)/(a*b) := by
  let m := a • ξ+b • η
  let F (s : ℝ) := exp (s+siteVariance m/2)/(a*b)
  have lim : Tendsto F atBot (𝓝 0) := by
    simpa only [zero_div] using!
      (Real.tendsto_exp_atBot.comp
        (tendsto_atBot_add_const_right atBot (siteVariance m/2) tendsto_id)).div_const (a*b)
  have deriv (s : ℝ) : HasDerivAt F (F s) s := by
    simpa only [one_mul,mul_one] using!
      (((hasDerivAt_id' s).add_const (siteVariance m/2)).exp.div_const (a*b))
  exact congrFun (by_increments (section_limit N g ξ η ha hb sum) lim deriv
    (line_increments N g ξ η ha hb sum)) s

end HeightGeometry.Edge
