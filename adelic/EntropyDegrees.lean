import AdelicResponse

/-!
# A scalar test for height zero and entropy

Keep the lattices fixed. One positive parameter detects the
whole zero set of arithmetic height. On information points the
same rank value is the Shannon entropy.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit FiltrationCone Filter Topology
  Finset ParabolicBundle ModP Discrete EntropyCone DigitProfile RealFiltration
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}


open IsDedekindDomain ValuedModule

/-- The ordinary arithmetic degree with no local modification. -/
def arithmeticTable (X : FiltrationCone F) (k : ℕ) (A : X.M.Sub Unit) : ℝ :=
  X.boxDeg 0 A / k.factorial

/-- One independent rank test for the squared norm of the response. -/
def arithmeticEnergy (x : X) (t : ℝ) : ℝ :=
  rankValue (Set.ofPred (fun A => IsDefinableFrom X.steps A))
    (Degree.tilt (arithmeticTable X) x t)

/-- A quadratic upper bound for the Lipschitz height at price Λ. -/
def rankPrice (Λ : ℝ≥0) (x : X) (t : ℝ) : ℝ :=
  (‖x‖^2 + (t*Λ)^2 - arithmeticEnergy x t)/(2*t)

local notation "Z" => (0 : HeightOneSpectrum (𝓞 F) → X)
local notation "T₀" => Rate.test NNReal.factorial_pos ∅ Z

private theorem empty_test (X : FiltrationCone F) :
    Rate.test NNReal.factorial_pos ∅ (0 : HeightOneSpectrum (𝓞 F) → X) = 0 := by
  ext p
  simp [Rate.test]

theorem height_by_price (Λ : ℝ≥0) (x : X) (a : ℝ) :
    a ≤ lipschitzHeight Λ x ↔ ∀ t : ℝ, 0 < t → a ≤ rankPrice Λ x t := by
  have : IsLocalSum Λ T₀ := by rw [empty_test]; infer_instance
  have eq := Rate.arithmetic_rank_value (Λ := Λ) ∅ Z x a
  simpa only [empty_test,AdelicModel.adelicDeg,GlobalLattices.pair,sum_empty,add_zero,
    rankPrice,arithmeticEnergy,arithmeticTable,Degree.tilt] using! eq

theorem zero_iff_energy (x : X) {t : ℝ} (ht : 0 < t) :
    HeightLE x 0 ↔ arithmeticEnergy x t = ‖x‖^2 := by
  have instance0 : IsLocalSum 0 T₀ := by rw [empty_test]; infer_instance
  obtain ⟨p,eq,c,mem,hit⟩ := Rate.arithmetic_response ∅ Z instance0 x ht
  have h : ‖p‖^2 = arithmeticEnergy x t := by
    simpa only [AdelicModel.adelicDeg,GlobalLattices.pair,sum_empty,add_zero,
      arithmeticEnergy,arithmeticTable,Degree.tilt] using! ((eq p).mp rfl).1
  rw [empty_test,Pi.zero_apply,sub_zero] at hit
  have pos := Rate.nonneg NNReal.factorial_pos Rate.large_factorial mem
  have cost := mul_nonneg (mul_pos two_pos ht).le pos
  constructor
  · intro hx
    have low := (Rate.absolute_from_ranks (Λ := 0) ∅ Z x 0).mp hx t ht
    have le : ‖x‖^2 - arithmeticEnergy x t ≤ 0 := by
      simpa only [empty_test,Pi.zero_apply,sub_zero,mul_zero,AdelicModel.adelicDeg,
        GlobalLattices.pair,sum_empty,add_zero,arithmeticEnergy,arithmeticTable,Degree.tilt]
        using! low
    linarith only [le,h,hit,cost,sq_nonneg (dist p x)]
  intro val
  have same : p = x := dist_le_zero.mp (by nlinarith only [val,h,hit,cost])
  have free : c = 0 := le_antisymm (le_of_mul_le_mul_left
    (by linarith only [val,h,hit,sq_nonneg (dist p x)]) (mul_pos two_pos ht)) pos
  exact same ▸ free ▸ (Rate.factorial ..).mp mem

theorem entropy_from_ranks (X : FiltrationCone F) {α : Type} {Y : SampleSpace → α}
    (fin : DependsOnFinite Y) {t : ℝ} (ht : 0 < t) :
    arithmeticEnergy (info X Y) t = entropy Y := by
  have free : HeightLE (info X Y) 0 := fun Λ => by simp [lipschitzHeight_info]
  exact ((zero_iff_energy _ ht).mp free).trans (norm_info_sq fin)

end HeightGeometry
