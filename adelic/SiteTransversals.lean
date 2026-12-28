import SiteArray
import ArrayLimit
import FrameProjections

/-!
# All transversals give the same score distribution

Normalize an array of 2^k rows by the square root of its
row count. The sum over selected cells then has the law
of the initial linear combination.
-/

noncomputable section
open NumberField Discrete Discrete.PartitionProfile MeasureTheory ProbabilityTheory
  Function Filter Topology
open scoped NNReal
namespace HeightGeometry.Frame
open Mixture FlatLaw
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Sublattice (A.M.Sub Unit)} {E : A.M.Sub Unit → Set Ω}
  (h : Law D P E) (inside : ∀ ξ, (A.filtration (ofCoeffs ξ)).StepsIn D)
local notation "G" => (AdelicModel.toGaussianModel A)
local notation "r(" ξ ")" => FlatLaw.read E (GaussianModel.filtration G (ofCoeffs ξ))
local notation "cell(" i ")" => (Finsupp.single i (1:ℝ))
local notation "X(" i ")" => (fun n => r(copy cell(i) n))
local notation "V(" i "," k "," ω ")" => (variances X(i) k ω)
local notation "phase₀(" ξ ")" => (∫ ω, phase (r(ξ) ω) ∂P)
local notation "L(" i "," t "," k "," ω ")" => ((factor t V(i,k,ω)) : ℂ)
variable {I J : Type} [Fintype I] [Fintype J] {a : I → Site} (ha : Injective a) (x : I → ℝ)
local notation "vector" => (∑ i, Finsupp.single (a i) (x i))
include h inside

theorem copy_law (ξ : Site →₀ ℝ) :
    Dyadic P (fun n => r(copy ξ n)) r(ξ) :=
  fun s _ e => dyadic G h inside ξ s e

theorem finite_sum (v : J → Site →₀ ℝ) :
    r(∑ j, v j) =ᵐ[P] fun ω => ∑ j, r(v j) ω := by
  simpa only [one_smul,dotProduct,one_mul] using
    Tower.read_dot A inside h v (fun _ => 1)

include ha in
theorem transversals_law {k : ℕ} (n : Fintype.card J = 2^k)
    (l : J ↪ ℕ) (w : I → J → ℕ) (hw : ∀ i, Injective (w i)) :
    IdentDistrib (fun ω => ∑ i, ∑ j, x i * X(a i) (w i j) ω / Real.sqrt (Fintype.card J))
      r(vector) P P := by
  obtain ⟨g,e⟩ := transversal_profile ha x l w hw
  have m := same G h inside (g := Symmetry.ofLocalPerm g) e
  have t := Tower.read_dot A inside h (fun p : I × J => copy cell(a p.1) (w p.1 p.2))
    (fun p => x p.1)
  have s := finite_sum A h inside (fun j => copy vector (l j))
  have b := (IdentDistrib.of_ae_eq m.aemeasurable_fst t).symm.trans
    (m.trans (IdentDistrib.of_ae_eq m.aemeasurable_snd s))
  have eq := (copy_law A h inside vector).average l l.injective n 1
  simp only [one_mul,← Finset.sum_div] at eq
  simpa only [dotProduct,Fintype.sum_prod_type,← Finset.sum_div] using
    (b.div_const _).trans eq

include ha in
theorem array_phase (k : ℕ) :
    (∫ ω, ∏ i, blockPhase X(a i) (x i) k ω ∂P) = phase₀(vector) := by
  let z (ω : Ω) (i : I) := normalized (array (grid k) X(a i) ω) (x i)
  refine (array_average (P := P) z (Y := r(vector)) ?_).2
  intro c
  exact transversals_law A h inside ha x (k := k) (Fintype.card_fin _) Fin.valEmbedding
    (fun i j => grid k (j,c i j)) (fun i _ _ e => (Prod.mk.inj ((grid k).injective e)).1)

variable (top : ⊤ ∈ D) (bot : ⊥ ∈ D)
include ha top bot in
theorem factor_phase :
    Tendsto (fun k => ∫ ω, ∏ i, L(a i,x i,k,ω) ∂P) atTop (𝓝 phase₀(vector)) := by
  refine factors_limit (P := P) (X := fun i => X(a i)) (Y := fun i => r(cell(a i)))
    (fun i => copy_law A h inside cell(a i)) (fun _ _ => h.measurable _)
    (fun _ => h.measurable _) ?_ ?_ x (array_phase A h inside ha x)
  · exact fun i => h.integrable (inside cell(a i)) (one G) top bot
  exact fun i => h.square_integrable (inside cell(a i)) (one G) top bot

end HeightGeometry.Frame
