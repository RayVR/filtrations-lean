import MaxLayer

/-!
# A quotient by the sum of two columns

Each common frame gives the same rank at a given level.
Integrate before the choice of the opposite pair.
-/

noncomputable section
open NumberField ValuedModule RankModule MetricLattice ValuedLattice
  CompleteMetricLattice RealFiltration Filter Topology Set
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
open Gaussian Discrete Discrete.PartitionProfile AdelicModel Branch
  MeasureTheory ProbabilityTheory FlatLaw Mixture
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F) (d : ℕ+)
  {D : Sublattice (A.M.Sub Unit)}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : A.M.Sub Unit → Set Ω} (h : FlatLaw.Law D μ E)
  (inside : ∀ ξ, (A.filtration (ofCoeffs ξ)).StepsIn D)
  (top : ⊤ ∈ D) (bot : ⊥ ∈ D)
local notation "G" => (AdelicModel.toGaussianModel A)
local notation "r(" ξ ")" => (FlatLaw.read E (GaussianModel.filtration G (ofCoeffs ξ)))
local notation "st(" ξ "," t ")" => (RealFiltration.step (GaussianModel.filtration G (ofCoeffs ξ)) t)
local notation "T" => (Unit ⊕ Unit)
local notation "Vec" => ((Site →₀ ℝ) × ℝ)
local notation "row(" O ")" => (Matrix.of fun (_ : Unit) (_ : T) => (1:O))
local notation "s₀(" g "," ξ ")" => (frame g (ξ,0))
local notation "m(" ξ "," ζ "," ω ")" => (max (r(ξ) ω) (r(ζ) ω))
local notation "q(" ξ ")" => (Real.sqrt (siteVariance ξ))
local notation "bit" => ((2,0):Site)
local notation "std" => (Finsupp.single bit (Real.sqrt (Real.log 2))⁻¹)
variable (ξ ζ : Site →₀ ℝ) (g : LocalPerm)
local notation "read₀(" s ")" =>
  (lovasz (fun U : (GaussianModel.M G).Sub T => dim (Sub.map row(F) U)) (Windows.input G s))

include h inside top bot in
theorem pair_expectation :
    read₀(pairOf s₀(g,ξ) s₀(g,ζ)) = ∫ ω, m(ξ,ζ,ω) ∂μ := by
  let e := Symmetry.ofLocalPerm g
  have shift (u : Site →₀ ℝ) (t : ℝ) :
      mark A ((s₀(g,u)).1,t-(s₀(g,u)).2) = (A.action e).app st(u,t) := by
    change (A.filtration (g • ofCoeffs u)).step (t-0) = _
    rw [sub_zero]
    exact congrArg (fun x : A.M.Filtration => x.step t) (A.filtration_smul e (ofCoeffs u))
  have sh (t : ℝ) :
      (Windows.input G (pairOf s₀(g,ξ) s₀(g,ζ))).step t =
        ((A.action e).app st(ξ,t)).directSum ((A.action e).app st(ζ,t)) := by
    rw [column_labels,markedBox,Sub.box_sum,Sub.box_unit,Sub.box_unit]
    exact congrArg₂ Sub.directSum (shift ξ t) (shift ζ t)
  have i : Integrable (Function.uncurry (fun t ω => layer m(ξ,ζ,ω) t)) (volume.prod μ) :=
    max_integrable A h inside top bot ξ ζ
  have r := integral_integral_swap i
  simp_rw [layer_int,max_integral A h inside] at r
  rw [← r,lovasz]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [sh,pair_map,← (A.action e).app_sup,(A.action e).dim_app,
    Windows.rank_ref row(F) sum_onto]
  simp

include h inside top bot in
theorem read_mean_zero : (∫ ω, r(ξ) ω ∂μ) = 0 := by
  have l := (Frame.standard_law A h inside top bot ξ).integral_eq
  have k := (Frame.standard_law A h inside top bot (-ξ)).integral_eq
  rw [siteVariance_neg,← l] at k
  have e := read_scale A inside h ξ (-1)
  simp only [neg_one_smul,neg_one_mul] at e
  rw [integral_congr_ae e,integral_neg] at k
  linarith

end HeightGeometry.Tower
