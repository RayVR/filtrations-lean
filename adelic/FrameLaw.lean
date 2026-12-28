import CoefficientFlat
import DyadicCopies

/-!
# Dyadic stability of every profile

Take the copies of any vector of coefficients on disjoint
sets of sites. On the probability space of this frame,
the sum over any set of 2^k copies has the law of the
original variable multiplied by the square root of 2^k.
This uses no probabilistic independence.
-/

noncomputable section
open MeasureTheory ProbabilityTheory MetricLattice CompleteMetricLattice RealFiltration
  Filter Topology Set Discrete Discrete.PartitionProfile CatZeroCone RankModule
open scoped ENNReal NNReal RealInnerProductSpace

namespace HeightGeometry.Frame

open FlatLaw
variable {K : Type} [Field K] (G : GaussianModel K)
local notation "W" => G.M.Sub Unit
local notation "seed(" ξ ")" => G.filtration (ofCoeffs (ξ))
local notation "Vec" => (Site →₀ ℝ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Sublattice (G.M.Sub Unit)} {E : G.M.Sub Unit → Set Ω}
  (h : Law D P E) (inside : ∀ ξ : Site →₀ ℝ, (G.filtration (ofCoeffs ξ)).StepsIn D)
local notation "r(" ξ ")" => FlatLaw.read E (G.filtration (ofCoeffs (ξ)))
include h inside


theorem sum_eq (s : Finset ℕ) (u : ℕ → Vec) :
    r(∑ i ∈ s, u i) =ᵐ[P] fun ω => ∑ i ∈ s, r(u i) ω := by
  induction s using Finset.induction_on with
  | empty =>
    have z := inside 0
    have hz : (seed(0) ∔ seed(0)).StepsIn D := by rw [← G.filtration_ofCoeffs_add]; exact inside _
    have eq := h.add z z hz (one G)
    rw [← G.filtration_ofCoeffs_add,zero_add] at eq
    rw [Finset.sum_empty]
    filter_upwards [eq] with ω e
    rw [Finset.sum_empty]
    linarith only [e]
  | @insert i s hi ih =>
    have hs := inside (∑ j ∈ s, u j)
    have hall := inside (u i + ∑ j ∈ s, u j)
    rw [G.filtration_ofCoeffs_add] at hall
    have eq := h.add (inside (u i)) hs hall (one G)
    rw [Finset.sum_insert hi,G.filtration_ofCoeffs_add]
    filter_upwards [eq,ih] with ω e a
    rw [Finset.sum_insert hi,e,a]

theorem same {ξ η : Vec} {g : Symmetry} (eq : g • ofCoeffs ξ = ofCoeffs η) :
    IdentDistrib r(η) r(ξ) P P := by
  refine ⟨(h.measurable _).aemeasurable,(h.measurable _).aemeasurable,?_⟩
  apply Measure.ext_of_Ici
  intro a
  rw [Measure.map_apply (h.measurable _) measurableSet_Ici,
    Measure.map_apply (h.measurable _) measurableSet_Ici]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (measure_ne_top P _)).mp
  change P.real {ω | a ≤ r(η) ω} = P.real {ω | a ≤ r(ξ) ω}
  rw [h.tail_mass (inside η) (one G),h.tail_mass (inside ξ) (one G),
    ← eq,G.filtration_smul]
  exact (G.action g).dim_app _

theorem dyadic (ξ : Vec) (s : Finset ℕ) {k : ℕ} (n : s.card = 2^k) :
    IdentDistrib (fun ω => ∑ i ∈ s, r(copy ξ i) ω)
      (fun ω => Real.sqrt (s.card:ℝ) * r(ξ) ω) P P := by
  obtain ⟨g,hg⟩ := copies s ξ n
  let c := NNReal.sqrt (2^k)
  have eq : g • ofCoeffs (c • ξ) = ofCoeffs (∑ i ∈ s, copy ξ i) := by
    have profile : c • ofCoeffs ξ = ofCoeffs (c • ξ) :=
      by simpa using nnreal_smul_smul_ofCoeffs c 1 ξ
    rwa [← profile]
  have hc := inside (c • ξ)
  rw [scale_coeff] at hc
  have sc := h.scale (inside ξ) (one G) (c := c) (by unfold c; positivity) hc
  rw [← scale_coeff] at sc
  have eq' : Real.sqrt (s.card:ℝ) = c := by
    rw [n,Nat.cast_pow,Nat.cast_two]
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) c.coe_nonneg,← NNReal.coe_mul]
    simp [c,NNReal.mul_self_sqrt]
  rw [eq']
  exact (IdentDistrib.of_ae_eq (h.measurable _).aemeasurable
    (sum_eq G h inside s (copy ξ))).symm.trans
      ((same G h inside eq).trans (.of_ae_eq (h.measurable _).aemeasurable sc))

end HeightGeometry.Frame
