import VarianceEvents

/-!
# Disjoint copies of an entire Gaussian frame

Each injection preserves the site variances. The pairing
of two natural numbers provides countably many independent
copies for the strong law.
-/

noncomputable section
open NumberField Discrete Discrete.PartitionProfile MeasureTheory ProbabilityTheory
  Function Filter Topology
open scoped NNReal
namespace HeightGeometry.Frame
open Mixture FlatLaw
variable (ρ : ProbabilityMeasure ℝ≥0)
local notation "Samples" => (ℝ≥0 × (Site → ℝ))
local notation "μ(" ρ ")" => (Measure.prod (↑ρ : Measure ℝ≥0) SiteLaw.law)
local notation "lin(" ξ "," ω ")" => (Finsupp.linearCombination ℝ (Prod.snd ω) ξ)
local notation "scale(" ω ")" => (Real.sqrt (Prod.fst (ω : Samples):ℝ≥0))
local notation "q(" ξ ")" => (Real.sqrt (siteVariance ξ))

local notation "Vec" => (Site →₀ ℝ)
local notation "Sites" => (Site → ℝ)
local notation "bit" => ((2,0) : Site)
local notation "V₀" => (SiteLaw.weight bit)
local notation "row₀" => (fun i : ℕ => ((2,i) : Site))
local notation "observed" => (fun ω : Sites => varianceOf V₀ (ω ∘ row₀))
local notation "val₀(" ξ ")" => (fun ω : Sites => Finsupp.linearCombination ℝ ω ξ)
open Set

local notation "pick(" i ")" => (slot Nat.pairEquiv.toEmbedding i)
local notation "sites(" i ")" => (relabelSite pick(i))
local notation "block(" i ")" => (fun ω : Sites => ω ∘ sites(i))
local notation "γ" => (SiteLaw.law)

theorem all_independent : iIndepFun (fun (i : Site) (ω : Sites) => ω i) γ :=
  iIndepFun_infinitePi (P := fun i => gaussianReal 0 (SiteLaw.weight i))
    (X := fun _ => id) fun _ => measurable_id

theorem block_measurable (i : ℕ) : Measurable block(i) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem block_law (i : ℕ) : IdentDistrib block(i) id γ γ := by
  refine ⟨(block_measurable i).aemeasurable,measurable_id.aemeasurable,?_⟩
  have e := (iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun j (ω : Sites) => ω (sites(i) j))
    (fun _ => measurable_pi_apply _)).mp (all_independent.precomp sites(i).injective)
  rw [Measure.map_id]
  refine e.trans ?_
  simp only [SiteLaw.law,Measure.infinitePi_map_eval]
  rfl

theorem blocks_independent {i j : ℕ} (ne : i ≠ j) :
    IndepFun block(i) block(j) γ := by
  let S (n : ℕ) := range sites(n)
  have dis : Disjoint (S i) (S j) := by
    rw [disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    have u : Nat.pairEquiv (j,y.2) = Nat.pairEquiv (i,x.2) := (Prod.mk.inj e).2
    exact ne (Prod.mk.inj (Nat.pairEquiv.injective u)).1.symm
  let k (n : ℕ) (z : S n → ℝ) (x : Site) := z ⟨sites(n) x,x,rfl⟩
  have m (n) : Measurable (k n) := Measurable.of_eval fun _ => measurable_pi_apply _
  exact (all_independent.indepFun_set _ _ dis
    (fun _ => measurable_pi_apply _)).comp (m i) (m j)

end HeightGeometry.Frame
