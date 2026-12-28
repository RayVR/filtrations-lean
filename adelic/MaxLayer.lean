import PairSweep
import FrameMeasure

/-!
# The mean maximum for two columns in the same frame

The event at a fixed level is the join of two steps.
The signed layers remain integrable also for unbounded scores.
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

theorem max_layer (x y t : ℝ) :
    layer (max x y) t = max (layer x t) (layer y t) := by
  rcases le_total x y with l|l
  · rw [max_eq_right l,max_eq_right]
    unfold layer
    split_ifs <;> norm_num
    all_goals grind
  · rw [max_eq_left l,max_eq_left]
    unfold layer
    split_ifs <;> norm_num
    all_goals grind

include h inside top bot

theorem max_integrable :
    Integrable (fun z : ℝ × Ω => layer m(ξ,ζ,z.2) z.1) (volume.prod μ) := by
  simp_rw [max_layer]
  exact (h.layer_product (inside ξ) (Frame.one G) top bot).sup
    (h.layer_product (inside ζ) (Frame.one G) top bot)

omit top bot in
theorem max_integral (t : ℝ) :
    (∫ ω, layer m(ξ,ζ,ω) t ∂μ) =
      dim (st(ξ,t) ⊔ st(ζ,t)) - if t ≤ 0 then 1 else 0 := by
  let S := {ω | t ≤ m(ξ,ζ,ω)}
  have ms : MeasurableSet S :=
    measurableSet_le measurable_const ((h.measurable _).sup (h.measurable _))
  have eq : E (st(ξ,t) ⊔ st(ζ,t)) =ᵐ[μ] S := by
    refine (h.sup (inside ξ t) (inside ζ t)).trans ?_
    filter_upwards [h.level (inside ξ) (Frame.one G) t,h.level (inside ζ) (Frame.one G) t]
      with ω hx hy
    exact (or_congr hx hy).trans le_max_iff.symm
  have e : μ.real S = dim (st(ξ,t) ⊔ st(ζ,t)) :=
    (measureReal_congr eq).symm.trans (h.mass (D.sup_mem (inside ξ t) (inside ζ t)))
  change (∫ ω, S.indicator (1 : Ω → ℝ) ω - (if t ≤ 0 then (1:ℝ) else 0) ∂μ) = _
  have i : Integrable (S.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator ms
  rw [integral_sub i (integrable_const _),
    integral_indicator_one ms,e,integral_const,probReal_univ,one_smul]

end HeightGeometry.Tower
