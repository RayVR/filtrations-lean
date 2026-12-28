import EmpiricalVariance

/-!
# The intrinsic variance law

The model fixes both measures uniquely. The ranks of the steps
of one normalized binary profile determine them, over any field.
-/

noncomputable section
open NumberField Discrete Discrete.PartitionProfile MeasureTheory ProbabilityTheory
  Function Filter Topology
open scoped NNReal
namespace HeightGeometry.Frame
open Mixture FlatLaw
variable (ρ : ProbabilityMeasure ℝ≥0)
local notation "Samples" => (ℝ≥0 × (Site → ℝ))
local notation "μ(" ρ ")" => (Measure.prod (↑ρ : Measure ℝ≥0) SiteLaw.law)
local notation "lin(" ξ "," ω ")" => (Finsupp.linearCombination ℝ (Prod.snd ω) ξ)
local notation "scale(" ω ")" => (Real.sqrt (Prod.fst (ω : Samples):ℝ≥0))
local notation "q(" ξ ")" => (Real.sqrt (siteVariance ξ))
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
open Gaussian RankModule
local notation "Vec" => (Site →₀ ℝ)
local notation "Sites" => (Site → ℝ)
local notation "bit" => ((2,0) : Site)
local notation "std" => (Finsupp.single bit (Real.sqrt (Real.log 2))⁻¹)
local notation "rank(" A "," u "," t ")" =>
  (dim (RealFiltration.step (GaussianModel.filtration (AdelicModel.toGaussianModel A)
    (ofCoeffs u)) t))

theorem variance_unique {ρ σ : ProbabilityMeasure ℝ≥0}
    (h : Tower.FrameLaw A (rescaled ρ)) (k : Tower.FrameLaw A (rescaled σ)) : ρ = σ := by
  let a : ℕ → Site := fun n => (2,n)
  have inj : Injective a := fun _ _ e => (Prod.mk.inj e).2
  have w (i : ℕ) : SiteLaw.weight (a i) = SiteLaw.weight bit := rfl
  have pos : 0 < SiteLaw.weight bit := by
    apply NNReal.coe_pos.mp
    change 0 < Real.log (PNat.val bit.1)
    norm_num
    exact Real.log_pos (by norm_num)
  apply ProbabilityMeasure.toMeasure_injective
  rw [← observed_variance ρ inj w pos,← observed_variance σ inj w pos,frame_unique A h k]

theorem unique_variance :
    ∃! ρ : ProbabilityMeasure ℝ≥0, Tower.FrameLaw A (rescaled ρ) := by
  obtain ⟨ρ,_,_,h⟩ := frame_exists A
  exact ⟨ρ,h,fun _ k => variance_unique A k h⟩

theorem calibration (ξ : Vec) (t : ℝ) :
    rank(A,ξ,t) = if q(ξ) = 0 then (if t ≤ 0 then 1 else 0)
      else rank(A,std,(t / q(ξ))) := by
  obtain ⟨Ω,m,P,D,E,h,top,bot,all⟩ := flat_law A.toGaussianModel
  have law := (standard_law A h all top bot ξ).map_eq
  let Y := fun ξ => read E (A.filtration (ofCoeffs ξ))
  have eq := congrArg (fun ν : Measure ℝ => ν.real (Set.Ici t)) law
  rw [Measure.real_def,Measure.map_apply (h.measurable _) measurableSet_Ici,
    Measure.real_def,Measure.map_apply ((h.measurable _).const_mul _) measurableSet_Ici] at eq
  change (P : Measure Ω).real {ω | t ≤ Y ξ ω} =
    (P : Measure Ω).real {ω | t ≤ q(ξ) * Y std ω} at eq
  refine (h.tail_mass (all ξ) (one A.toGaussianModel) t).symm.trans (eq.trans ?_)
  split_ifs with z le
  · simp [z,le]
  · simp [z,le]
  have pos := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm z)
  refine Eq.trans ?_ (h.tail_mass (all std) (one A.toGaussianModel) (t / q(ξ)))
  exact congrArg (Measure.real (P : Measure Ω)) (Set.ext fun _ => (div_le_iff₀' pos).symm)

variable {F' : Type} [Field F'] [NumberField F'] (B : AdelicModel F')

theorem binary_test {ν : Measure Sites} (law : Tower.FrameLaw A ν) :
    Tower.FrameLaw B ν ↔ ∀ t : ℝ, rank(A,std,t) = rank(B,std,t) := by
  refine ⟨fun h t => (law std t).trans (h std t).symm,fun eq ξ t => ?_⟩
  rw [← law ξ t,calibration B,calibration A,eq]

end HeightGeometry.Frame
