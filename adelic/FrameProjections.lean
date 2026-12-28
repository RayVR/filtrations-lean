import EventScores

/-!
# Linear projections of the scores

In the probability representation the coefficient
vectors act linearly, with equality almost everywhere
for each fixed linear combination. Thus the marginal
laws give every finite joint law.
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
variable {n : ℕ} [NeZero n] (S : A.M.Sub Unit) (p : Matrix I J (𝓞 F))
local notation "Q₀" => (adicQuotient (𝓞 F) P n)
local notation "R₀" => (reduction L n)
local notation "V₀" => (Reduction.app R₀ S)
local notation "Res(" n ")" => (𝓞 F ⧸ (HeightOneSpectrum.asIdeal v)^n)
local notation "mod₀(" n ")" => (Ideal.Quotient.mk ((HeightOneSpectrum.asIdeal v)^n))
local notation "red(" n "," p ")" => (Matrix.map p mod₀(n))
open Gaussian Discrete Discrete.PartitionProfile
variable {D : Sublattice (A.M.Sub Unit)}
  (closed : IsClosed (D : Set (A.M.Sub Unit)))
  (all : ∀ ξ, (A.filtration (ofCoeffs ξ)).StepsIn D)
local notation "st(" u "," t ")" => (RealFiltration.step (GaussianModel.filtration (AdelicModel.toGaussianModel A) (ofCoeffs u)) t)
local notation "step₀(" u "," t ")" => (Reduction.app R₀ st(u,t))
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : A.M.Sub Unit → Set Ω} (law : FlatLaw.Law D μ E)
  (U T : J → A.M.Sub Unit) (inside : ∀ j, U j ∈ D) (Z : A.M.Sub Unit)
local notation "sample" => (fun ω => logImage v (restrictColumns p (Set.ofPred fun j => ω ∈ E (U j))) n)
local notation "rank(" Z ")" =>
  ((n:ℝ) * (HeightOneSpectrum.logNorm v) *
    dim (Sub.map p (Sub.box fun j => Reduction.app R₀ (Z ⊓ U j))))
local notation "read₀(" u ")" => (FlatLaw.read E (GaussianModel.filtration
  (AdelicModel.toGaussianModel A) (ofCoeffs u)))
variable (ξ : J → Site →₀ ℝ) (a : J → ℝ)
local notation "probes" => (fun ω j => read₀(ξ j) ω)
local notation "inputs" => (Sub.box (fun j => st(ξ j,a j)))
open ProbabilityTheory
local notation "Ξ(" u ")" => (GaussianModel.filtration (AdelicModel.toGaussianModel A) (ofCoeffs u))
local notation "V(" u ")" => (NNReal.mk (siteVariance u) siteVariance_nonneg)
local notation "atSites" => (fun (ω : Site → ℝ) j => (Finsupp.linearCombination ℝ ω) (ξ j))

include law all
variable (u w : Site →₀ ℝ)

theorem read_add :
    read₀(u+w) =ᵐ[μ] fun ω => read₀(u) ω + read₀(w) ω := by
  rw [A.filtration_ofCoeffs_add]
  exact law.add (all u) (all w) (by rw [← A.filtration_ofCoeffs_add]; exact all _)
    (Frame.one A.toGaussianModel)

theorem read_zero : read₀(0) =ᵐ[μ] fun _ => 0 := by
  have e := read_add A all law 0 0
  rw [zero_add] at e
  filter_upwards [e] with ω h
  linarith only [h]

theorem read_scale (a : ℝ) :
    read₀(a • u) =ᵐ[μ] fun ω => a * read₀(u) ω := by
  have pos (b : ℝ) (hb : 0 < b) :
      read₀(b • u) =ᵐ[μ] fun ω => b * read₀(u) ω := by
    let c : ℝ≥0 := ⟨b,hb.le⟩
    have e := Frame.scale_coeff A.toGaussianModel c u
    change read₀(c • u) =ᵐ[μ] _
    rw [e]
    exact law.scale (all u) (Frame.one A.toGaussianModel) (c := c) hb (e ▸ all _)
  rcases lt_trichotomy 0 a with h|rfl|h
  · exact pos _ h
  · simpa using read_zero A all law
  have e := read_add A all law (a • u) (-a • u)
  rw [← add_smul,add_neg_cancel,zero_smul] at e
  filter_upwards [e,pos _ (neg_pos.mpr h),read_zero A all law] with ω h₁ h₂ h₃
  rw [h₃,h₂,neg_mul] at h₁
  linarith only [h₁]

theorem read_dot (x : J → ℝ) :
    read₀(∑ j, x j • ξ j) =ᵐ[μ] fun ω => x ⬝ᵥ probes ω := by
  classical
  suffices ∀ s : Finset J, read₀(∑ j ∈ s, x j • ξ j) =ᵐ[μ]
      fun ω => ∑ j ∈ s, x j * read₀(ξ j) ω from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using read_zero A all law
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    filter_upwards [read_add A all law (x j • ξ j) (∑ l ∈ s, x l • ξ l),
      read_scale A all law (ξ j) (x j),ih] with ω e f h
    rw [e,f,h,Finset.sum_insert hj]

/-- A probability measure on site values represents a frame if all
linear tests have the prescribed ranks at every closed threshold. -/
def FrameLaw (A : AdelicModel F) (ν : Measure (Site → ℝ)) : Prop :=
  ∀ (u : Site →₀ ℝ) (b : ℝ), dim ((A.filtration (ofCoeffs u)).step b) =
    (ν.map (fun ω => Finsupp.linearCombination ℝ ω u)).real (Ici b)

theorem joint_scores
    {ν : Measure (Site → ℝ)} [IsProbabilityMeasure ν] (lawν : FrameLaw A ν) :
    IdentDistrib probes atSites μ ν := by
  have m : Measurable probes := Measurable.of_eval fun _ => law.measurable _
  have t : Measurable atSites := Measurable.of_eval fun j =>
    Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_pi_apply _)
  refine ⟨m.aemeasurable,t.aemeasurable,Joins.joint_distribution m t fun x => ?_⟩
  let y := ∑ j, x j • ξ j
  have mY : Measurable (fun ω : Site → ℝ => Finsupp.linearCombination ℝ ω y) :=
    Finset.measurable_sum _ fun _ _ => measurable_const.mul (measurable_pi_apply _)
  let : IsProbabilityMeasure (ν.map (fun ω => Finsupp.linearCombination ℝ ω y)) :=
    ⟨by rw [Measure.map_apply mY MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  have eq := (law.identified (all y) (Frame.one A.toGaussianModel) (lawν y)).map_eq
  rw [Measure.map_id] at eq
  rw [← Measure.map_congr (read_dot A all law ξ x),eq]
  apply Measure.map_congr
  refine Eventually.of_forall fun ω => ?_
  simp only [y,_root_.map_sum,_root_.map_smul,smul_eq_mul]
  rfl

end HeightGeometry.Tower
