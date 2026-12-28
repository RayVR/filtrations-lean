import SiteTransversals
import ExponentialGap

/-!
# One and two coordinates

The characteristic functions have zero imaginary part.
A test on a pair reads a product of two real factors.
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
theorem cosine_limit {f : ℕ → Ω → ℝ} {y : Ω → ℝ} (hy : Measurable y)
    (e : Tendsto (fun k => ∫ ω, (f k ω:ℂ) ∂P) atTop (𝓝 (∫ ω, phase (y ω) ∂P))) :
    Tendsto (fun k => ∫ ω, f k ω ∂P) atTop (𝓝 (∫ ω, Real.cos (y ω) ∂P)) ∧
      (∫ ω, phase (y ω) ∂P) = ↑(∫ ω, Real.cos (y ω) ∂P) := by
  have r : (∫ ω, phase (y ω) ∂P).re = ∫ ω, Real.cos (y ω) ∂P := by
    have q : (∫ ω, (phase (y ω)).re ∂P) = (∫ ω, phase (y ω) ∂P).re :=
      integral_re (phase_integrable hy.aemeasurable)
    simp only [phase,Complex.exp_ofReal_mul_I_re] at q
    exact q.symm
  have cast (k) : (∫ ω, (f k ω:ℂ) ∂P) = ((∫ ω, f k ω ∂P : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ) (f := f k)
  simp only [cast] at e
  have eq := (Complex.continuous_re.tendsto _).comp e
  simp only [Function.comp_def,Complex.ofReal_re,r] at eq
  exact ⟨eq,tendsto_nhds_unique e ((Complex.continuous_ofReal.tendsto _).comp eq)⟩

theorem one_factor (l : Site) :
    Tendsto (fun k => ∫ ω, f(l,t,k,ω) ∂P) atTop (𝓝 C(δ(l,t))) ∧
      phase₀(δ(l,t)) = ↑C(δ(l,t)) := by
  apply cosine_limit (h.measurable _)
  have eq := factor_phase A h inside (a := fun _ : Unit => l)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => t) top bot
  simpa only [Fintype.prod_unique,Fintype.sum_unique] using eq

include ij in
theorem pair_factor :
    Tendsto (fun k => ∫ ω, f(i,t,k,ω) * f(j,u,k,ω) ∂P)
      atTop (𝓝 C(δ(i,t)+δ(j,u))) := by
  have inj : Injective (fun b : Bool => if b then i else j) := by
    intro a b
    cases a <;> cases b <;> simp [ij,Ne.symm ij]
  exact (cosine_limit (P := P) (f := fun k ω => f(i,t,k,ω) * f(j,u,k,ω))
    (y := r(δ(i,t)+δ(j,u))) (h.measurable _) (by
      simpa only [Fintype.prod_bool,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
        Complex.ofReal_mul] using
        factor_phase A h inside inj (fun b => if b then t else u) top bot)).1

omit h inside top bot in
theorem factor_sq (t : ℝ) (v : ℝ≥0) :
    factor t v ^ 2 = factor (Real.sqrt 2*t) v := by
  unfold factor
  rw [sq,← Real.exp_add,mul_pow,Real.sq_sqrt (by norm_num)]
  congr 1
  ring

theorem square_factor (l : Site) :
    Tendsto (fun k => ∫ ω, f(l,t,k,ω) ^ 2 ∂P)
      atTop (𝓝 C(δ(l,(Real.sqrt 2*t)))) := by
  simp_rw [factor_sq]
  exact (one_factor A h inside top bot _ l).1

end HeightGeometry.Frame
