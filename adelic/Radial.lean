import EqualAlphabet

/-!
# One reading for a linear combination

If each site factor approaches the corresponding factor of
one fixed site, the squared coefficients add on that site.
In particular every combination on one alphabet is radial.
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
theorem factor_sum (v : ℝ≥0) (s : I → ℝ) (t : ℝ) (e : t^2 = ∑ i, s i ^ 2) :
    (∏ i, (factor (s i) v:ℂ)) = (factor t v:ℂ) := by
  rw [← Complex.ofReal_prod]
  unfold factor
  rw [← Real.exp_sum,Finset.sum_neg_distrib,← Finset.sum_div,
    ← Finset.sum_mul,e]

include ha in
theorem collapse (b : Site) (s : I → ℝ) (t : ℝ) (e : t^2 = ∑ i, s i ^ 2)
    (eq : ∀ i, Tendsto (fun k => ∫ ω, ‖L(a i,x i,k,ω) - L(b,s i,k,ω)‖ ∂P)
      atTop (𝓝 0)) :
    phase₀(vector) = phase₀(δ(b,t)) := by
  have int (j : Site) (u : ℝ) (k : ℕ) : Integrable (fun ω => L(j,u,k,ω)) P :=
    (int_factor A h j u k).ofReal (𝕜 := ℂ)
  have bd (j : Site) (u : ℝ) (k : ℕ) (ω) : ‖L(j,u,k,ω)‖ ≤ 1 := by
    rw [Complex.norm_real]
    exact factor_bound _ _
  have lim := replace_limit
    (fun i k ω => L(a i,x i,k,ω)) (fun i k ω => L(b,s i,k,ω))
    (fun i => int (a i) (x i)) (fun i => int b (s i))
    (fun i => bd (a i) (x i)) (fun i => bd b (s i)) eq
    (factor_phase A h inside ha x top bot)
  simp only [factor_sum _ s t e] at lim
  have base := factor_phase A h inside (a := fun _ : Unit => b)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => t) top bot
  simp only [Fintype.prod_unique,Fintype.sum_unique] at base
  exact tendsto_nhds_unique lim base

include ha in
theorem radial (b : Site) (size : ∀ i, (a i).1 = b.1)
    (e : t^2 = ∑ i, x i ^ 2) :
    phase₀(vector) = phase₀(δ(b,t)) :=
  collapse A h inside ha x top bot b x t e (fun i =>
    equal_alphabet A h inside top bot (x i) (size i))

end HeightGeometry.Frame
