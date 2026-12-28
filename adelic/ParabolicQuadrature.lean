import ParabolicTransform
import ParabolicMinimum

/-!
# The parabolic gradient from exchange

The input is the dimension of a space of sections at each twist.
The abstract theorem constructs the regular gradient first. The
comparison with the marked filtration then uses uniqueness.
-/

noncomputable section
open ParabolicBundle RankModule WeightCone BundleFiltration LimitBundleFiltration
  CatZeroCone CatZeroCone.Ultralimit Filter Topology Finset RealFiltration MetricLattice
  JetGeometry
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Layers

variable {K : Type} [Field K] [Infinite K] {M : RankModule K}

local notation "W" => Ultrapower M.Filtration
local notation "B" => LimitBundleFiltration W
local notation "U" => (hyperfilter ℕ)
local notation "allB" => (ofConst U (indicator (⊤ : Subbundle M)) : B)
local notation "pt(" S ")" => (ofFamily U (fun k => indicator (S k)) : B)
local notation "level(" z "," R "," j ")" =>
  (ofFamily U (fun k => indicator (RealFiltration.step (z k) ((j : ℕ) + (1:ℝ) - (R : ℕ)))) : B)
variable {I : Type} [Fintype I] (ν : I ↪ OnePoint K) (z : I → Ultrapower M.Filtration)

local notation "gain(" p ")" => (∑ i, localParabolicDegree (ν i) (z i) (p))
local notation "markAt(" k ")" =>
  (fun i => scale (Ultrapower M.Filtration) k • Ultralimit.out (z i) k)
local notation "Γ" => (fun (k : ℕ) (A : Subbundle M) =>
  BundleFiltration.parabolicDegree ν markAt(k) (indicator A) / (scale (Ultrapower M.Filtration) k : ℝ))
local notation "P" => degreeSupport (Subbundle.finiteDegree M) Γ

local notation "D₀" => (Subbundle.finiteDegree M : Set (Subbundle M))
local notation "E" => Degree.witnesses (Subbundle.finiteDegree M) Γ

theorem parabolic_gradient :
    ∃ h : B, h ∈ P ∧ boundedPart h = h ∧ h.DegreeLE (gain(h) - ‖h‖^2) ∧
      (∀ p : B, ∀ d : ℝ, boundedPart p = p → p.DegreeLE d → gain(p) - d ≤ ⟪h,p⟫) ∧
      ∀ b : ℝ, FlagBound D₀ Γ b → ‖h‖^2 ≤ b := by
  have zero (k : ℕ) : Γ k ⊥ = 0 := by
    simp [parabolicDegree_indicator,BundleFiltration.localDegree]
  obtain ⟨h,mem,hit,all,sharp⟩ := Degree.gradient_of_linear (D := D₀)
    Subbundle.top_mem_finiteDegree Subbundle.bot_mem (fun _ a _ b => Sublattice.inf_mem a b)
    (fun _ a _ b => Sublattice.sup_mem a b) (section_exchange ν z) zero (parabolic_linear ν z)
  obtain ⟨reg,le⟩ := (parabolic_epigraph ν z h _).mp hit
  rw [neg_add_eq_sub] at le
  refine ⟨h,mem,reg,le,fun p d fixed low => ?_,sharp⟩
  have inside : (p,d-gain(p)) ∈ closure E := by
    rw [parabolic_epigraph,sub_add_cancel]
    exact ⟨fixed,low⟩
  simpa only [neg_sub] using all p _ inside

theorem parabolic_exact (b : ℝ) (bound : FlagBound (Subbundle.finiteDegree M) Γ b) :
    ‖boundedPart (hnFiltration ν z)‖^2 ≤ b := by
  obtain ⟨p,mem,_,_,_,sharp⟩ := parabolic_gradient ν z
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans
    (((marked_minimum ν z).2 p mem).trans (sharp _ bound))

theorem parabolic_from_ranks (b : ℝ) :
    ‖boundedPart (hnFiltration ν z)‖^2 ≤ b ↔ RankBound (Subbundle.finiteDegree M) Γ b := by
  have bot (k : ℕ) : Γ k ⊥ = 0 := by
    simp [parabolicDegree_indicator,BundleFiltration.localDegree]
  exact ⟨rank_bound_of_member (marked_minimum ν z).1,
    fun h => parabolic_exact ν z b (h.nested bot)⟩

end HeightGeometry.Layers
