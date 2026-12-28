import CutReferences

/-!
# The area under the cut profile

All real filtrations are allowed. Integrability of each tail
follows from the logarithmic Lipschitz bound. Vary one
reference and the other tail cancels exactly.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix MetricLattice
  ValuedLattice CompleteMetricLattice PlaceModule PlaceModule.IntegralStructure
  RealFiltration CatZeroCone Filter Topology Set
open scoped NNReal RealInnerProductSpace CatZeroCone
namespace HeightGeometry.Tower
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : HeightOneSpectrum (𝓞 F))
local notation "W" => (⊤ : A.M.Sub Unit)
local notation "L" => (LocalLattices.toIntegralStructure (A.lattices v))
local notation "P" => (LocalLattices.place (A.lattices v))
local notation "d(" a ")" => (a • (1 : Matrix Unit Unit (𝓞 F)))

variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
  (p : Matrix I J (𝓞 F)) (q : Matrix I H (𝓞 F)) (d : ℕ+)
  (U : A.M.Sub J) (V : A.M.Sub H)
open AdelicModel Tensor MeasureTheory
open scoped House
local notation "K(" p ")" => (Matrix.mapAlgebraMap F p)
local notation "r(" k ")" => (reduction L k)
local notation "δ" => (d:𝓞 F)
local notation "Mark" => (Discrete.PartitionProfile × ℝ)
variable [DecidableEq I] (x : RealFiltration (A.M.Sub J)) (y : RealFiltration (A.M.Sub H))
  {a b : ℝ}
local notation "full" => (Real.log d * Fintype.card I)
local notation "cap(" t "," b ")" =>
  (RealFiltration.step (RealFiltration.const («L» := A.M.Sub I) b) t)

omit [DecidableEq I] in
theorem modular_tail (b : ℝ) :
    Integrable ((Ioi b).indicator fun t => modularRank A p d (x.step t)) := by
  have h := x.integrable_sub_of_lipschitzWith (const b) (modular_lipschitz A p d)
  refine (h.indicator (s := Ioi b) measurableSet_Ioi).congr (.of_forall fun t => ?_)
  by_cases e : t ∈ Ioi b
  · rw [Set.indicator_of_mem e,Set.indicator_of_mem e,RealFiltration.step_const,
      ite_eq_right (not_le.mpr e),modular_bot,sub_zero]
  rw [Set.indicator_of_notMem e,Set.indicator_of_notMem e]

theorem reference_split (le : a ≤ b) (t : ℝ) :
    referenceCut A p q d x y a b t =
      (Ioi b).indicator (fun u => modularRank A p d (x.step u)) t +
      (Ioi (-a)).indicator (fun u => modularRank A q d (y.step u)) (-t) +
      (Icc a b).indicator (fun _ => full) t := by
  rw [reference_cases A p q d x y le]
  simp only [Set.indicator,mem_Ioi,mem_Icc,neg_lt_neg_iff]
  split_ifs <;> grind

theorem reference_integrable (le : a ≤ b) :
    Integrable (referenceCut A p q d x y a b) := by
  have c : IntegrableOn (fun _ : ℝ => full) (Icc a b) :=
    integrableOn_const (by simp [Real.volume_Icc])
  exact (((modular_tail A p d x b).add (modular_tail A q d y (-a)).comp_neg).add
    (c.integrable_indicator measurableSet_Icc)).congr
      (.of_forall fun t => (reference_split A p q d x y le t).symm)

def modularArea (a b : ℝ) := ∫ t, referenceCut A p q d x y a b t

theorem area_formula (le : a ≤ b) :
    modularArea A p q d x y a b =
      (∫ t in Ioi b, modularRank A p d (x.step t)) +
      (∫ t in Ioi (-a), modularRank A q d (y.step t)) + (b-a) * full := by
  have c : IntegrableOn (fun _ : ℝ => full) (Icc a b) :=
    integrableOn_const (by simp [Real.volume_Icc])
  have l := modular_tail A p d x b
  have r := modular_tail A q d y (-a)
  unfold modularArea
  simp only [reference_split A p q d x y le]
  erw [integral_add (l.add r.comp_neg) (c.integrable_indicator measurableSet_Icc)]
  simp only [Pi.add_apply]
  rw [integral_add l r.comp_neg,integral_neg_eq_self,integral_indicator measurableSet_Ioi,
    integral_indicator measurableSet_Ioi,integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le le,
    intervalIntegral.integral_const,smul_eq_mul]

theorem area_difference (le : a ≤ b) :
    modularArea A p q d x y a b - modularArea A p q d x y a a =
      ∫ t in a..b, full - modularRank A p d (x.step t) := by
  rw [modularArea,modularArea,← integral_sub (reference_integrable A p q d x y le)
    (reference_integrable A p q d x y le_rfl),intervalIntegral.integral_of_le le,
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with t
  rw [reference_cases A p q d x y le,reference_cases A p q d x y le_rfl]
  simp only [Set.indicator,mem_Ioc]
  split_ifs <;> grind

end HeightGeometry.Tower
