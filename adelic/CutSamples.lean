import SymbolCut
import PairedScale

/-!
# A finite state integral on a fixed sample

The use of strict upper levels changes the two-sided cut
only at finitely many times. A reflected sample changes the
sign of the variable score and keeps the same constant.
-/

noncomputable section
open NumberField Matrix MeasureTheory Finset Discrete Gaussian
open scoped NNReal
namespace HeightGeometry.Cuts
open Tower
variable {F : Type} [Field F] [NumberField F] {I J : Type} [Fintype I] [Fintype J]
  (p : Matrix I J (𝓞 F)) (d : ℕ+)
local notation "R" => (𝓞 F ⧸ Ideal.span ({(d:𝓞 F)} : Set (𝓞 F)))
local notation "hom₀" => (Ideal.Quotient.mk (Ideal.span ({(d:𝓞 F)} : Set (𝓞 F))))
local notation "bill₀(" S ")" => (stateLog p d (S : Set J) (S : Set J)ᶜ)
local notation "cost₀" => (fun a : Finset J => bill₀(a))

open ProbabilityTheory Filter
local notation "Sites" => (Site → ℝ)
local notation "V" => ((Site →₀ ℝ) × ℝ)
variable (z : J → V) (g : LocalPerm)
local notation "dg" => ((Module.finrank ℚ F):ℝ)
local notation "value(" ω ")" => (∫ t, stateCost p d z ω t)
local notation "offset" => (fun j => Prod.snd (z j))
local notation "noise(" ω ")" => (fun j => Finsupp.linearCombination ℝ ω (Prod.fst (z j)))
local notation "up(" S "," x "," t ")" => (Finset.filter (fun i => t < x i) S)
local notation "price(" c "," x ")" => (∫ t : ℝ, c up(univ,x,t))
local notation "sum₀(" x "," y "," s ")" => (fun i => x i + (s:ℝ) * y i)
local notation "g(" c "," x "," y "," s ")" =>
  (price(c,sum₀(x,y,s)) + price(c,sum₀(x,y,(-s))))
local notation "pair(" s "," ω ")" => g(cost₀,offset,noise(ω),s)
local notation "meas" => SiteLaw.law
variable (A B : AdelicModel F) (onto : Function.Surjective p.mulVec)
local notation "sw(" A ")" => (arithmeticSweep A p d (fun _ => g) z)

omit [NumberField F] [Fintype I] in
theorem sample_price (ω : Sites) (s : ℝ) :
    value((s • ω)) = price(cost₀,sum₀(offset,noise(ω),s)) := by
  have e (j : J) : SiteLaw.score (s • ω) (z j) =
      (z j).2 + s * Finsupp.linearCombination ℝ ω (z j).1 := by
    change Finsupp.linearCombination ℝ (s • ω) (z j).1 + (z j).2 = _
    rw [add_comm]
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,Pi.smul_apply,Finset.mul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => mul_left_comm ..)
  have off : ∀ᵐ t : ℝ, ∀ j, t ≠ SiteLaw.score (s • ω) (z j) :=
    ae_all_iff.mpr fun j => ae_iff.mpr (by simp)
  refine integral_congr_ae ?_
  filter_upwards [off] with t ht
  dsimp only [stateCost]
  apply congrArg₂ (stateLog p d)
  · ext j
    simp only [Set.mem_ofPred_eq,mem_coe,mem_filter,mem_univ,true_and,← e]
    exact ⟨fun h => lt_of_le_of_ne h (ht j),le_of_lt⟩
  · ext j
    simp only [Set.mem_ofPred_eq,Set.mem_compl_iff,mem_coe,mem_filter,
      mem_univ,true_and,not_lt,← e]

omit [NumberField F] [Fintype I] in
theorem reflected_sample (ω : Sites) (s : ℝ) :
    pair(s,ω) = value((s • ω)) + value((s • (-ω))) := by
  rw [smul_neg,← neg_smul,sample_price,sample_price]

theorem reflect_preserves : MeasurePreserving (fun ω : Sites => -ω) meas meas := by
  refine ⟨by fun_prop,?_⟩
  have k := Measure.infinitePi_map_pi (fun i => gaussianReal 0 (SiteLaw.weight i))
    (f := fun _ : Site => fun z : ℝ => -z) (fun _ => measurable_id.neg)
  simpa only [gaussianReal_map_neg,neg_zero] using! k

theorem add_reflection {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : X → X}
    (h : MeasurePreserving f ν ν) {k : X → ℝ} (i : Integrable k ν) :
    Integrable (fun x => k x + k (f x)) ν ∧
    (∫ x, k x + k (f x) ∂ν) = 2 * ∫ x, k x ∂ν := by
  have j : Integrable (fun x => k (f x)) ν := h.integrable_comp_of_integrable i
  refine ⟨i.add j,?_⟩
  have m : AEStronglyMeasurable k (ν.map f) := h.map_eq.symm ▸ i.aestronglyMeasurable
  rw [integral_add i j,← integral_map h.measurable.aemeasurable m,h.map_eq,two_mul]

end HeightGeometry.Cuts
