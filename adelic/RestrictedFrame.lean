import InfiniteBlocks

/-!
# The distribution on a subspace of a frame

Intersect each threshold with a given element of the
distributive lattice. The resulting ranks determine a
finite measure on the full sequence of sites.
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
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
open Gaussian RankModule
open ValuedModule ValuedLattice RealFiltration
  MetricLattice CompleteMetricLattice Set
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Sublattice (A.M.Sub Unit)} {E : A.M.Sub Unit → Set Ω}
  (h : Law D P E) (inside : ∀ ξ, (A.filtration (ofCoeffs ξ)).StepsIn D)
  (closed : IsClosed (D : Set (A.M.Sub Unit))) (top : ⊤ ∈ D) (bot : ⊥ ∈ D)
local notation "G" => (AdelicModel.toGaussianModel A)
local notation "v(" i ")" => (Finsupp.single i (1:ℝ))
local notation "st(" u "," t ")" => (RealFiltration.step (GaussianModel.filtration G (ofCoeffs u)) t)
local notation "r(" ξ ")" => FlatLaw.read E (GaussianModel.filtration G (ofCoeffs ξ))
local notation "readSite" => (fun ω (i : Site) => r(v(i)) ω)
local notation "Act(" g ")" => (GaussianModel.action G (Symmetry.ofLocalPerm g))
local notation "fixes(" g "," X ")" => (ValuedModule.Reduction.app (Hom.toReduction Act(g)) X = X)

variable {X : A.M.Sub Unit} (x : X ∈ D)
  (fixed : ∀ g : LocalPerm, (A.action (Symmetry.ofLocalPerm g)).app X = X)
local notation "marked(" X ")" => (Measure.map readSite (Measure.restrict P (E X)))
local notation "Z₀" => (observed ∘ readSite)
local notation "std" => (Finsupp.single bit (Real.sqrt (Real.log 2))⁻¹)

theorem by_linear_tests {α β : Measure Sites} [IsFiniteMeasure α] [IsFiniteMeasure β]
    (eq : ∀ ξ : Vec, α.map val₀(ξ) = β.map val₀(ξ)) : α = β := by
  refine IsProjectiveLimit.unique (α := fun _ : Site => ℝ)
    (P := fun s => β.map s.restrict) ?_ (fun _ => rfl)
  intro s
  have m : Measurable (s.restrict (π := fun _ : Site => ℝ)) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  apply Joins.joint_distribution m m
  intro u
  specialize eq (∑ i : s, u i • v(i.val))
  simp only [map_sum,_root_.map_smul,Finsupp.linearCombination_single,smul_eq_mul,one_mul] at eq
  exact eq

include h inside

theorem read_sites (ξ : Vec) : r(ξ) =ᵐ[P] val₀(ξ) ∘ readSite := by
  induction ξ using Finsupp.induction_linear with
  | zero => simpa only [_root_.map_zero,comp_def] using Tower.read_zero A inside h
  | add ξ η i j =>
    filter_upwards [Tower.read_add A inside h ξ η,i,j] with ω a b c
    simp only [a,b,c,comp_apply,map_add]
  | single i t =>
    have eq := Tower.read_scale A inside h v(i) t
    simpa only [Finsupp.smul_single,smul_eq_mul,mul_one,Finsupp.linearCombination_single,
      comp_def] using eq

theorem sampled_step (ξ : Vec) (t : ℝ) :
    E st(ξ,t) =ᵐ[P] readSite ⁻¹' (val₀(ξ) ⁻¹' Ici t) := by
  filter_upwards [h.level (inside ξ) (one G) t,read_sites A h inside ξ] with ω a b
  exact a.trans (by rw [b]; rfl)

include x in
theorem marked_rank (ξ : Vec) (t : ℝ) :
    (Measure.map val₀(ξ) marked(X)).real (Ici t) = dim (st(ξ,t) ⊓ X) := by
  have m : Measurable val₀(ξ) :=
    Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_pi_apply _)
  rw [Measure.real_def, Measure.map_apply m measurableSet_Ici,
    Measure.map_apply (coord_measurable A h) (m measurableSet_Ici),
    Measure.restrict_apply ((coord_measurable A h) (m measurableSet_Ici)),← Measure.real_def]
  refine Eq.trans (measureReal_congr ?_) (h.2 _ (inside ξ t) _ x)
  filter_upwards [sampled_step A h inside ξ t] with ω a
  exact and_congr a.symm Iff.rfl

end HeightGeometry.Frame
