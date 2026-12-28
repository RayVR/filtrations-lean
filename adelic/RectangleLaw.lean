import PairedLeaves

/-!
# The joint law from the ranks of two-step intersections

The closed upper rectangles determine the measure,
even in the presence of atoms. Any common symmetry
acts on both filtrations and preserves these ranks.
-/

noncomputable section
open Discrete Discrete.PartitionProfile CatZeroCone
open scoped CatZeroCone RealInnerProductSpace NNReal
namespace HeightGeometry.Frame

variable {K : Type} [Field K] {G : GaussianModel K} {x y z w : G.M.Filtration}
local notation "C(" i "," x ")" => (Symmetry.copy i • x)
local notation "R(" a "," x ")" => (Symmetry.rotation a • x)
local notation "self(" x ")" =>
  (GaussianModel.IsSelfSimilar (G := G) (fun c : ℝ≥0 => c • x))
local notation "dot(" a "," i ")" => ((UnitPair.toFun a i : ℝ≥0) : ℝ)
local notation "emb(" x "," y ")" => (C(0,x) ∔ C(1,y))

namespace ProfileSum
open Set Function Filter
variable {e f : ℕ ↪ ℕ} {σ τ : Symmetry}

open MeasureTheory ProbabilityTheory MetricLattice CompleteMetricLattice RealFiltration FlatLaw
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Sublattice (G.M.Sub Unit)} {E : G.M.Sub Unit → Set Ω}
  (h : Law D P E) (flat : IsFlat {x : G.M.Filtration | x.StepsIn D})
local notation "r(" x ")" => (FlatLaw.read E x)
local notation "size(" k ")" => (NNReal.sqrt ((2:ℝ≥0)^k))
local notation "double(" a "," k "," x ")" => (a • (size(k) • x))
local notation "valAt(" a "," x ")" => (FlatLaw.read E (a • x))

open RankModule ValuedModule
open scoped ENNReal
local notation "both(" x "," y ")" => (fun ω => (r(x) ω,r(y) ω))
local notation "both₀(" s "," x "," y ")" =>
  (fun ω => ((s : ℝ)*r(x) ω,(s : ℝ)*r(y) ω))
local notation "meet(" x "," y "," a "," b ")" =>
  ((RealFiltration.step x a) ⊓ (RealFiltration.step y b))


theorem ext_rectangles (μ ν : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (h : ∀ a b, μ (Ici a ×ˢ Ici b) = ν (Ici a ×ˢ Ici b)) : μ = ν := by
  apply Measure.ext_prod
  intro s t hs ht
  have first (b : ℝ) : μ (s ×ˢ Ici b) = ν (s ×ˢ Ici b) := by
    have key : (μ.restrict (Prod.snd ⁻¹' Ici b)).map Prod.fst =
        (ν.restrict (Prod.snd ⁻¹' Ici b)).map Prod.fst := by
      apply Measure.ext_of_Ici
      intro a
      rw [Measure.map_apply measurable_fst measurableSet_Ici,
        Measure.map_apply measurable_fst measurableSet_Ici,
        Measure.restrict_apply (measurable_fst measurableSet_Ici),
        Measure.restrict_apply (measurable_fst measurableSet_Ici)]
      exact h a b
    have e := congrArg (fun m : Measure ℝ => m s) key
    simpa only [Measure.map_apply measurable_fst hs,Measure.restrict_apply (measurable_fst hs)]
      using! e
  have key : (μ.restrict (Prod.fst ⁻¹' s)).map Prod.snd =
      (ν.restrict (Prod.fst ⁻¹' s)).map Prod.snd := by
    apply Measure.ext_of_Ici
    intro b
    rw [Measure.map_apply measurable_snd measurableSet_Ici,
      Measure.map_apply measurable_snd measurableSet_Ici,
      Measure.restrict_apply (measurable_snd measurableSet_Ici),
      Measure.restrict_apply (measurable_snd measurableSet_Ici),inter_comm]
    exact first b
  have e := congrArg (fun m : Measure ℝ => m t) key
  simpa only [Measure.map_apply measurable_snd ht,Measure.restrict_apply (measurable_snd ht),
    inter_comm (Prod.snd ⁻¹' t)] using! e

include h

theorem rectangle_mass (u : x.StepsIn D) (v : y.StepsIn D) (a b : ℝ) :
    P.real {ω | a ≤ r(x) ω ∧ b ≤ r(y) ω} = dim meet(x,y,a,b) := by
  have e : E meet(x,y,a,b) =ᵐ[P] {ω | a ≤ r(x) ω ∧ b ≤ r(y) ω} := by
    filter_upwards [h.level u (one G) a,h.level v (one G) b,h.inf (u a) (v b)] with ω i j f
    exact f.trans (and_congr i j)
  exact (measureReal_congr e).symm.trans (h.mass (D.inf_mem (u a) (v b)))

theorem sym_mass (a b : ℝ) (σ : Symmetry)
    (u : (σ • x).StepsIn D) (v : (σ • y).StepsIn D) :
    P.real {ω | a ≤ r((σ • x)) ω ∧ b ≤ r((σ • y)) ω} = dim meet(x,y,a,b) := by
  rw [rectangle_mass h u v]
  exact (congrArg dim ((G.action σ).app_inf (x.step a) (y.step b))).symm.trans
    ((G.action σ).dim_app _)

theorem sym_identical (s : ℝ≥0) (pos : 0 < s)
    (u : (σ • s • x).StepsIn D) (v : (σ • s • y).StepsIn D)
    (a : (τ • x).StepsIn D) (b : (τ • y).StepsIn D) :
    IdentDistrib both((σ • s • x),(σ • s • y)) both₀(s,(τ • x),(τ • y)) P P := by
  have i := (h.measurable (σ • s • x)).prodMk (h.measurable (σ • s • y))
  have j := ((h.measurable (τ • x)).const_mul (s : ℝ)).prodMk
    ((h.measurable (τ • y)).const_mul (s : ℝ))
  refine ⟨i.aemeasurable,j.aemeasurable,ext_rectangles _ _ (fun l r => ?_)⟩
  rw [Measure.map_apply i (measurableSet_Ici.prod measurableSet_Ici),
    Measure.map_apply j (measurableSet_Ici.prod measurableSet_Ici)]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _) (measure_ne_top P _)).mp
  change P.real {ω | l ≤ r((σ • s • x)) ω ∧ r ≤ r((σ • s • y)) ω} =
    P.real {ω | l ≤ s * r((τ • x)) ω ∧ r ≤ s * r((τ • y)) ω}
  have p : (0:ℝ) < s := pos
  simp only [← div_le_iff₀' p]
  rw [sym_mass h _ _ σ u v,sym_mass h _ _ τ a b,step_smul pos.ne',step_smul pos.ne']

end ProfileSum
end HeightGeometry.Frame
