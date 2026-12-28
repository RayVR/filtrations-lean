import ArithmeticArea

/-!
# Read the modular rank from areas

Use the left derivative so the rank at a jump includes
the whole tied step. Both matrices and both filtrations
can be chosen independently.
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

theorem area_reads_modular (t : ℝ) :
    Tendsto (fun s => full - (modularArea A p q d x y s t -
        modularArea A p q d x y s s) / (t-s))
      (𝓝[<] t) (𝓝 (modularRank A p d (x.step t))) := by
  let R (u : ℝ) := modularRank A p d (x.step u)
  let E (u : ℝ) := full - R u
  have mono : Monotone E := fun _ _ h =>
    sub_le_sub le_rfl (modular_mono A p d (x.antitone_step h))
  have cont : Tendsto R (𝓝[<] t) (𝓝 (R t)) :=
    (modular_lipschitz A p d).continuous.continuousAt.tendsto.comp (x.continuousWithinAt_step t)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds cont ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s lt
    have h : s < t := lt
    rw [area_difference A p q d x y h.le,le_sub_comm,div_le_iff₀ (sub_pos.mpr h)]
    have r := intervalIntegral.integral_mono_on (μ := volume) h.le mono.intervalIntegrable
      (intervalIntegrable_const (c := E t)) (fun u hu => mono hu.2)
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at r
    exact r
  filter_upwards [self_mem_nhdsWithin] with s lt
  have h : s < t := lt
  rw [area_difference A p q d x y h.le,sub_le_comm,le_div_iff₀ (sub_pos.mpr h)]
  have r := intervalIntegral.integral_mono_on (μ := volume) h.le (intervalIntegrable_const (c := E s))
    mono.intervalIntegrable (fun u hu => mono hu.1)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at r
  exact r

theorem rank_of_areas {B : AdelicModel F} {w : RealFiltration (B.M.Sub J)}
    {z : RealFiltration (B.M.Sub H)}
    (h : ∀ s t : ℝ, s ≤ t →
      modularArea A p q d x y s t - modularArea A p q d x y s s =
        modularArea B p q d w z s t - modularArea B p q d w z s s) (t : ℝ) :
    modularRank A p d (x.step t) = modularRank B p d (w.step t) := by
  refine tendsto_nhds_unique ((area_reads_modular A p q d x y t).congr' ?_)
    (area_reads_modular B p q d w z t)
  filter_upwards [self_mem_nhdsWithin] with s lt
  rw [h s t (le_of_lt lt)]

end HeightGeometry.Tower
