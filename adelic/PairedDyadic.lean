import RectangleLaw
import NormalMixture

/-!
# Dyadic stability for every signed projection

The two coordinates use the same symmetry. The
outer linear combination is real and can have
negative coefficients. No opposite filtration has
to lie in the same flat.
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

open Mixture
local notation "atP(" i "," x ")" => (place i • x)
local notation "score(" a "," b "," x "," y ")" =>
  (fun ω : Ω => a * FlatLaw.read E x ω + b * FlatLaw.read E y ω)
local notation "coord(" i "," x ")" => (FlatLaw.read E (place i • x))


variable (u : ProfileSum G x) (v : ProfileSum G y)
  (left : ∀ i, (place i • x).StepsIn D) (right : ∀ i, (place i • y).StepsIn D)
include h flat u v left right

theorem projections (a b : ℝ) :
    Dyadic P (fun i => score(a,b,atP(i,x),atP(i,y))) score(a,b,atP(0,x),atP(0,y)) := by
  intro s k n
  obtain ⟨σ,i,g,j,l⟩ := dyadic_pair h flat u v left right s n
  have pos : 0 < size(k) := by positivity
  have id := sym_identical h _ pos i j (left 0) (right 0)
  let f (z : ℝ × ℝ) := a * z.1 + b * z.2
  have eq := id.comp (show Measurable f by unfold f; fun_prop)
  refine (IdentDistrib.of_ae_eq eq.aemeasurable_fst ?_).symm.trans
    (eq.trans (IdentDistrib.of_ae_eq eq.aemeasurable_snd ?_))
  · filter_upwards [g,l] with ω e d
    simp only [comp_apply,f,e,d,Finset.mul_sum,Finset.sum_add_distrib]
  have c : Real.sqrt (s.card:ℝ) = (size(k) : ℝ) := by
    rw [n,Nat.cast_pow,Nat.cast_two]
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (size(k)).coe_nonneg,← NNReal.coe_mul]
    simp [NNReal.mul_self_sqrt]
  refine Eventually.of_forall (fun ω => ?_)
  simp only [comp_apply,f,c]
  ring

theorem pair_mixture (top : ⊤ ∈ D) (bot : ⊥ ∈ D) (a b : ℝ) :
    ∃ ρ : ProbabilityMeasure ℝ≥0,
      IdentDistrib score(a,b,atP(0,x),atP(0,y)) sample P (joint ρ) ∧
      Integrable (fun v : ℝ≥0 => (v:ℝ)) ρ ∧
      (∫ v : ℝ≥0, (v:ℝ) ∂ρ) =
        ∫ ω, (a * coord(0,x) ω + b * coord(0,y) ω)^2 ∂P := by
  have m (i : ℕ) : Measurable score(a,b,atP(i,x),atP(i,y)) :=
    ((h.measurable _).const_mul a).add ((h.measurable _).const_mul b)
  have ix := h.integrable (left 0) (one G) top bot
  have iy := h.integrable (right 0) (one G) top bot
  have sx := h.square_integrable (left 0) (one G) top bot
  have sy := h.square_integrable (right 0) (one G) top bot
  apply (projections h flat u v left right a b).mixture m (m 0)
    ((ix.const_mul a).add (iy.const_mul b))
  refine (((sx.const_mul (2*a^2)).add (sy.const_mul (2*b^2))).mono'
    ((m 0).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_))
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Pi.add_apply]
  nlinarith only [sq_nonneg (a * coord(0,x) ω - b * coord(0,y) ω)]

end ProfileSum
end HeightGeometry.Frame
