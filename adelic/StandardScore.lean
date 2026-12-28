import CommonScale
import ProfileMixture

/-!
# Every linear form is a multiple in law of one fixed score

The reference is a binary site divided by the square root
of log 2. Its second moment is one. No choice of generalized
mean or of auxiliary prices enters this result.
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
local notation "bits(" S ")" => (Finsupp.indicator S (fun _ _ => (1:ℝ)))
local notation "cellLaw(" i "," t ")" => (∫ ω, Real.cos (t * r(cell(i)) ω) ∂P)
local notation "readCos(" ξ "," t ")" => (∫ ω, Real.cos (t * r(ξ) ω) ∂P)
local notation "g₀(" i ")" => (Real.log (PNat.val (Prod.fst (i : Site))))
local notation "bit" => ((2,0) : Site)
local notation "std" => (δ(bit,((Real.sqrt (Real.log 2))⁻¹)))
local notation "q(" ξ ")" => (Real.sqrt (siteVariance ξ))

omit h inside top bot in
theorem log_bit : g₀(bit) = Real.log 2 := by norm_num

omit h inside top bot in
theorem standard_norm :
    ‖A.filtration (ofCoeffs std)‖ ^ 2 = 1 := by
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ≥0 := ⟨(Real.sqrt (Real.log 2))⁻¹,by positivity⟩
  have s : std = c • bits({bit}) := by
    rw [NNReal.smul_def]
    ext j
    by_cases e : j = bit
    · subst j
      simp [c,Finsupp.indicator_apply]
      rfl
    simp [Finsupp.indicator_apply,e]
  rw [s,scale_coeff,CatZeroCone.norm_smul,mul_pow]
  have e : ‖A.filtration (ofCoeffs bits({bit}))‖^2 = Real.log 2 := A.norm_sq_eq
  rw [e]
  change (Real.sqrt (Real.log 2))⁻¹ ^ 2 * Real.log 2 = 1
  rw [inv_pow,Real.sq_sqrt pos.le,inv_mul_cancel₀ pos.ne']

theorem score_phase (ξ : Site →₀ ℝ) :
    phase₀(t • ξ) = phase₀((t * q(ξ)) • std) := by
  let y : ξ.support → ℝ := fun i => ξ i
  have e : (∑ i : ξ.support, δ(i.val,(y i))) = ξ :=
    (ξ.support.sum_attach (fun i => δ(i,(ξ i)))).trans (Finsupp.sum_single ξ)
  let s (i : ξ.support) := (t * y i) * Real.sqrt (g₀(i.val)/Real.log 2)
  have size : ((t * q(ξ)) * (Real.sqrt (Real.log 2))⁻¹)^2 = ∑ i, (s i)^2 := by
    simp only [s,mul_pow,inv_pow,Real.sq_sqrt siteVariance_nonneg,
      Real.sq_sqrt (Real.log_pos (by norm_num : (1:ℝ) < 2)).le]
    change t^2 * (∑ i ∈ ξ.support, ξ i ^ 2 * g₀(i)) * (Real.log 2)⁻¹ = _
    rw [← Finset.sum_attach ξ.support,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.sq_sqrt (div_nonneg (log_site_nonneg i) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)]
    unfold y
    ring
  have r := collapse A h inside (a := fun i : ξ.support => i.val)
    Subtype.val_injective (fun i => t*y i) top bot bit s _ size
    (fun i => by
      have lim := common_scale A h inside top bot (t*y i) i bit
        (by rw [log_bit]; exact Real.log_pos (by norm_num))
      rw [log_bit] at lim
      exact lim)
  have w : (∑ i : ξ.support, δ(i.val,(t*y i))) = t • ξ := by
    conv_rhs => rw [← e,Finset.smul_sum]
    simp only [Finsupp.smul_single,smul_eq_mul]
  rw [w] at r
  rw [Finsupp.smul_single,smul_eq_mul]
  exact r

theorem standard_law (ξ : Site →₀ ℝ) :
    IdentDistrib r(ξ) (fun ω => q(ξ) * r(std) ω) P P := by
  refine ⟨(h.measurable _).aemeasurable,((h.measurable _).const_mul _).aemeasurable,
    Measure.ext_of_charFun ?_⟩
  funext t
  rw [← phase_scale A h inside,score_phase A h inside top bot,
    phase_scale A h inside,char_map (h.measurable _),char_map ((h.measurable _).const_mul _)]
  simp only [mul_assoc]

theorem score_mixture :
    ∃ ρ : ProbabilityMeasure ℝ≥0, Integrable (fun v : ℝ≥0 => (v:ℝ)) ρ ∧
      (∫ v : ℝ≥0, (v:ℝ) ∂ρ) = 1 ∧ ∀ ξ : Site →₀ ℝ,
      IdentDistrib r(ξ) (fun p => q(ξ) * sample p) P (joint ρ) := by
  obtain ⟨ρ,r,i,m⟩ := read_mixture G h inside top bot std
  exact ⟨ρ,i,m.trans (standard_norm A),fun ξ => (standard_law A h inside top bot ξ).trans
    (r.const_mul _)⟩

end HeightGeometry.Frame
