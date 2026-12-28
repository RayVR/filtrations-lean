import LawDistance
import HeightSphere
import PairFactors

/-!
# Information distances control the marginal score laws

Use a different coupling for each pair of filtrations.
An action by a local permutation changes their distance
but preserves both one-dimensional laws.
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
open CatZeroCone CatZeroCone.Ultralimit ModP ModP.EntropyCone RealFiltration
local notation "Y(" x ")" => (GaussianModel.filtration G x)
local notation "at₀(" x ")" => (point (FiltrationCone.mk A) x)
local notation "readCos(" ξ "," t ")" => (∫ ω, Real.cos (t * r(ξ) ω) ∂P)

omit top bot in
theorem transported_law (ξ : Site →₀ ℝ) (g : LocalPerm)
    {B : Type*} [MeasurableSpace B] {Q : Measure B} [IsProbabilityMeasure Q]
    {T : Sublattice (A.M.Sub Unit)} {R : A.M.Sub Unit → Set B}
    (q : Law T Q R) (i : (A.filtration (g • ofCoeffs ξ)).StepsIn T) :
    IdentDistrib (read R Y(g • ofCoeffs ξ)) r(ξ) Q P := by
  refine ⟨(q.measurable _).aemeasurable,(h.measurable _).aemeasurable,?_⟩
  apply Measure.ext_of_Ici
  intro a
  rw [Measure.map_apply (q.measurable _) measurableSet_Ici,
    Measure.map_apply (h.measurable _) measurableSet_Ici]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top Q _) (measure_ne_top P _)).mp
  change Q.real {ω | a ≤ read R Y(g • ofCoeffs ξ) ω} = P.real {ω | a ≤ r(ξ) ω}
  rw [q.tail_mass i (one G),h.tail_mass (inside ξ) (one G),
    show g • ofCoeffs ξ = Symmetry.ofLocalPerm g • ofCoeffs ξ from rfl,
    GaussianModel.filtration_smul]
  exact (A.action (Symmetry.ofLocalPerm g)).dim_app _

omit top bot in
theorem transported_cos (ξ ζ : Site →₀ ℝ) (g l : LocalPerm) (u : ℝ) :
    |readCos(ξ,u) - readCos(ζ,u)| ≤
      |u| * dist at₀(g • ofCoeffs ξ) at₀(l • ofCoeffs ζ) := by
  obtain ⟨B,m,Q,T,R,q,f,e,a,b,c⟩ :=
    paired_law Y(g • ofCoeffs ξ) Y(l • ofCoeffs ζ) (one G)
  have left := ((transported_law A h inside ξ g q a).comp
    (u := fun x => Real.cos (u*x)) (by fun_prop)).integral_eq
  have right := ((transported_law A h inside ζ l q b).comp
    (u := fun x => Real.cos (u*x)) (by fun_prop)).integral_eq
  have step : dist at₀(g • ofCoeffs ξ) at₀(l • ofCoeffs ζ) =
      dist Y(g • ofCoeffs ξ) Y(l • ofCoeffs ζ) :=
    (isConeEmbedding_ofConst (𝒰 := hyperfilter ℕ)).isometry.dist_eq _ _
  simp only [Function.comp_def] at left right
  rw [← left,← right,step]
  exact q.cos_dist (one G) f e a b c u

end HeightGeometry.Frame
