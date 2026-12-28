import CellImage

/-!
# Expected log cardinality of a finite image

Split the input space along a finite list of events.
At each split both the integral and the image dimension
add. Use the finite image count at each terminal cell.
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
variable (dis : D.IsDistributive) (other : ∀ j, T j ∈ D)
  (cover : ∀ j, U j ⊔ T j = ⊤) (away : ∀ j, U j ⊓ T j = ⊥)
  (split : ∀ j, ((A.lattices v).reduction n).app (U j) ⊓ ((A.lattices v).reduction n).app (T j) = ⊥)

include law inside dis other cover away split

theorem event_induction (z : Z ∈ D) (s : Finset J)
    (off : ∀ j ∉ s, Z ≤ U j ∨ Z ⊓ U j = ⊥) :
    Integrable ((E Z).indicator sample) μ ∧
      (∫ ω, (E Z).indicator sample ω ∂μ) = rank(Z) := by
  classical
  induction s using Finset.induction_on generalizing Z with
  | empty => exact decided_image A v p law U inside Z z (fun j => off j (by simp))
  | @insert i s hi ih =>
    have rest (Y : A.M.Sub Unit) (j : J) (ne : j ≠ i) (h : j ∉ s) :
        Z ⊓ Y ≤ U j ∨ Z ⊓ Y ⊓ U j = ⊥ := by
      rcases off j (by simp [ne,h]) with l|r
      · exact Or.inl (inf_le_left.trans l)
      exact Or.inr (le_bot_iff.mp ((inf_le_inf inf_le_left le_rfl).trans_eq r))
    obtain ⟨l,e⟩ := ih (Z ⊓ U i) (D.inf_mem z (inside i)) (fun j h => by
      by_cases g : j = i
      · subst j; exact Or.inl inf_le_right
      exact rest _ j g h)
    obtain ⟨r,f⟩ := ih (Z ⊓ T i) (D.inf_mem z (other i)) (fun j h => by
      by_cases g : j = i
      · subst j
        right
        rw [inf_assoc,inf_comm (T i),away,inf_bot_eq]
      exact rest _ j g h)
    have u := law.partition (inside i) (other i) z (Frame.one A.toGaussianModel)
      (cover i) (away i) sample
    refine ⟨(l.add r).congr u.symm,?_⟩
    rw [integral_congr_ae u]
    simp only [Pi.add_apply]
    rw [integral_add l r,e,f,
      separate_box R₀ dis (inside i) (other i) z (cover i) (split i) U inside p,mul_add]

theorem event_image (top : ⊤ ∈ D) :
    Integrable sample μ ∧ (∫ ω, sample ω ∂μ) =
      (n:ℝ) * v.logNorm * dim (((r(n)).app (Sub.box U)).map p) := by
  obtain ⟨i,e⟩ := event_induction A v p law U T inside ⊤ dis other cover away split top
    Finset.univ (by simp)
  have a : (E ⊤).indicator sample =ᵐ[μ] sample := by
    filter_upwards [law.full top (Frame.one A.toGaussianModel)] with ω h
    exact indicator_of_mem (h.mpr trivial) _
  have u : (r(n)).app (Sub.box U) = Sub.box (fun j => (r(n)).app (U j)) :=
    (r(n)).isLax.map_box U
  refine ⟨i.congr a,?_⟩
  rw [← integral_congr_ae a,e,u]
  simp only [top_inf_eq]

end HeightGeometry.Tower
