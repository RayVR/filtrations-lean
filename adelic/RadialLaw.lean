import Radial

/-!
# Radial laws on a common alphabet

The full distribution of a linear form on a fixed alphabet
depends only on the Euclidean length of the coefficients.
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

omit top bot in
theorem phase_scale {ξ : Site →₀ ℝ} (u : ℝ) :
    phase₀(u • ξ) = charFun (P.map r(ξ)) u := by
  rw [char_map (h.measurable _)]
  apply integral_congr_ae
  filter_upwards [Tower.read_scale A inside h ξ u] with ω e
  rw [e]

include ha in
theorem radial_law (b : Site) (size : ∀ i, (a i).1 = b.1)
    (e : t^2 = ∑ i, x i ^ 2) :
    IdentDistrib r(vector) r(δ(b,t)) P P := by
  refine ⟨(h.measurable _).aemeasurable,(h.measurable _).aemeasurable,
    Measure.ext_of_charFun ?_⟩
  funext u
  rw [← phase_scale A h inside,← phase_scale A h inside,Finset.smul_sum]
  simp only [Finsupp.smul_single,smul_eq_mul]
  exact radial A h inside ha (fun i => u * x i) top bot (u*t) b size
    (by simp only [mul_pow,e,Finset.mul_sum])

omit h inside top bot in
theorem bit_coeff (S : Finset Site) : (∑ i : S, cell(i.val)) = bits(S) := by
  classical
  rw [show (∑ i : S, cell(i.val)) = ∑ i ∈ S, cell(i) from S.sum_attach (fun i => cell(i))]
  ext j
  simp [Finsupp.single_apply,Finsupp.indicator_apply]

omit top bot in
theorem cos_single (i : Site) (t : ℝ) :
    C(δ(i,t)) = cellLaw(i,t) := by
  have eq := Tower.read_scale A inside h cell(i) t
  rw [Finsupp.smul_single,smul_eq_mul,mul_one] at eq
  apply integral_congr_ae
  filter_upwards [eq] with ω e
  rw [e]

theorem block_cos (S : Finset Site) (b : Site) (size : ∀ i ∈ S, i.1 = b.1) (u : ℝ) :
    readCos(bits(S),u) = cellLaw(b,(u * Real.sqrt S.card)) := by
  have eq := radial_law A h inside (a := fun i : S => i.val) Subtype.val_injective
    (fun _ => 1) top bot (Real.sqrt S.card) b (fun i => size _ i.2)
    (by simp [Real.sq_sqrt])
  rw [bit_coeff] at eq
  have e := (eq.comp (u := fun x => Real.cos (u*x)) (by fun_prop)).integral_eq
  refine e.trans ?_
  have le := Tower.read_scale A inside h cell(b) (Real.sqrt S.card)
  rw [Finsupp.smul_single,smul_eq_mul,mul_one] at le
  apply integral_congr_ae
  filter_upwards [le] with ω z
  simp only [Function.comp_apply,z,mul_assoc]

end HeightGeometry.Frame
