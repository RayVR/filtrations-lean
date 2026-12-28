import PairFactors

/-!
# A criterion for equality of the scales

Two one-site readings and a two-site reading suffice.
The two parameters can have different normalizations.
-/

noncomputable section
open NumberField Discrete Discrete.PartitionProfile MeasureTheory ProbabilityTheory
  Function Filter Topology
open scoped NNReal
namespace HeightGeometry.Frame
open Mixture FlatLaw
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Sublattice (A.M.Sub Unit)} {E : A.M.Sub Unit → Set Ω}
  (h : Law D P E) (inside : ∀ ξ, (A.filtration (ofCoeffs ξ)).StepsIn D)
local notation "G" => (AdelicModel.toGaussianModel A)
local notation "r(" ξ ")" => FlatLaw.read E (GaussianModel.filtration G (ofCoeffs ξ))
local notation "cell(" i ")" => (Finsupp.single i (1:ℝ))
local notation "X(" i ")" => (fun n => r(copy cell(i) n))
local notation "V(" i "," k "," ω ")" => (variances X(i) k ω)
local notation "phase₀(" ξ ")" => (∫ ω, phase (r(ξ) ω) ∂P)
local notation "L(" i "," t "," k "," ω ")" => ((factor t V(i,k,ω)) : ℂ)
variable {I J : Type} [Fintype I] [Fintype J] {a : I → Site} (ha : Injective a) (x : I → ℝ)
local notation "vector" => (∑ i, Finsupp.single (a i) (x i))
include h inside
variable (top : ⊤ ∈ D) (bot : ⊥ ∈ D) {i j : Site} (ij : i ≠ j)
  (t u : ℝ)
local notation "δ(" i "," t ")" => (Finsupp.single i (t:ℝ))
local notation "C(" ξ ")" => (∫ ω, Real.cos (r(ξ) ω) ∂P)
local notation "f(" i "," t "," k "," ω ")" => (factor t V(i,k,ω))
include top bot

omit h inside top bot in
theorem factor_gap (s v : ℝ) (X Y : ℝ≥0) {a b : ℝ}
    (pa : 0 < a) (pb : 0 < b) (one : a+b=1)
    (es : s^2 = 2*a*t^2) (ev : v^2 = 2*b*u^2) :
    min a b * (factor t X - factor u Y)^2 ≤
      a * (factor t X)^2 + b * (factor u Y)^2 - factor s X * factor v Y := by
  have e := exp_gap (-(t^2*X/2)) (-(u^2*Y/2)) a b pa.le pb.le one
  have twice (z) : Real.exp (2*z) = Real.exp z ^ 2 := by rw [two_mul,Real.exp_add,sq]
  rw [twice,twice] at e
  unfold factor
  rw [← Real.exp_add,es,ev,
    show -(2*a*t^2*(X:ℝ)/2) + -(2*b*u^2*(Y:ℝ)/2) =
      2*(a * (-(t^2*X/2)) + b * (-(u^2*Y/2))) by ring]
  exact e

omit inside top bot in
theorem int_factor (i : Site) (t : ℝ) (k : ℕ) :
    Integrable (fun ω => f(i,t,k,ω)) P :=
  factor_integrable (X := X(i)) (fun _ => h.measurable _) t k

include ij in
theorem scale_equality (s v : ℝ) {a b : ℝ}
    (pa : 0 < a) (pb : 0 < b) (one : a+b=1)
    (es : s^2 = 2*a*t^2) (ev : v^2 = 2*b*u^2)
    (hy : C(δ(j,(Real.sqrt 2*u))) = C(δ(i,(Real.sqrt 2*t))))
    (hz : C(δ(i,s)+δ(j,v)) = C(δ(i,(Real.sqrt 2*t)))) :
    Tendsto (fun k => ∫ ω, ‖L(i,t,k,ω) - L(j,u,k,ω)‖ ∂P) atTop (𝓝 0) := by
  have e := square_factor A h inside top bot u j
  have z := pair_factor A h inside top bot ij s v
  rw [hy] at e
  rw [hz] at z
  refine gap_limit (fun k ω => f(i,t,k,ω)) (fun k ω => f(j,u,k,ω))
    (fun k ω => f(i,s,k,ω) * f(j,v,k,ω)) (int_factor A h i t) (int_factor A h j u)
    ?_ ?_ ?_ pa pb one (fun _ _ => factor_gap _ _ _ _ _ _ pa pb one es ev)
      (square_factor A h inside top bot t i) e z
  · simp_rw [factor_sq]
    exact int_factor A h i _
  · simp_rw [factor_sq]
    exact int_factor A h j _
  exact fun k => (int_factor A h j v k).bdd_mul (c := 1)
    (int_factor A h i s k).aestronglyMeasurable (.of_forall fun _ => factor_bound _ _)

end HeightGeometry.Frame
