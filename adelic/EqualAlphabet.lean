import ScaleEquality

/-!
# Sites with a common alphabet have the same scale

The law for two equal coefficients follows from one
rotation. Equality in the exponential mean inequality
then applies at every frequency.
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
variable (top : ⊤ ∈ D) (bot : ⊥ ∈ D) {i j : Site} (ij : i ≠ j)
  (t u : ℝ)
local notation "δ(" i "," t ")" => (Finsupp.single i (t:ℝ))
local notation "C(" ξ ")" => (∫ ω, Real.cos (r(ξ) ω) ∂P)
local notation "f(" i "," t "," k "," ω ")" => (factor t V(i,k,ω))
include top bot

omit top bot in
theorem site_law (size : i.1 = j.1) :
    IdentDistrib r(δ(j,t)) r(δ(i,t)) P P := by
  obtain ⟨g,e⟩ := assigned (a := fun _ : Unit => i) (b := fun _ => j)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
      (fun _ => size) (fun _ => t)
  simp only [Fintype.sum_unique] at e
  exact same G h inside (g := Symmetry.ofLocalPerm g) e

omit top bot in
include ij in
theorem double_law (size : i.1 = j.1) :
    IdentDistrib r(δ(i,t)+δ(j,t)) r(δ(i,(Real.sqrt 2*t))) P P := by
  let l := Fin.valEmbedding (n := 2)
  let a (k : Fin 2) := relabelSite (slot Nat.pairEquiv.toEmbedding (l k)) i
  have inj : Injective a := by
    intro x y e
    change (i.1,Nat.pairEquiv (l x,i.2)) = (i.1,Nat.pairEquiv (l y,i.2)) at e
    exact l.injective (Prod.mk.inj (Nat.pairEquiv.injective (Prod.mk.inj e).2)).1
  let b := ![i,j]
  have binj : Injective b := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [b,ij,Ne.symm ij]
  have sz (k) : (a k).1 = (b k).1 := by
    fin_cases k
    · rfl
    exact size
  obtain ⟨g,e⟩ := assigned inj binj sz (fun _ => t)
  have eq : g • ofCoeffs (∑ k, copy δ(i,t) (l k)) = ofCoeffs (δ(i,t)+δ(j,t)) := by
    simpa only [copy_single,Fin.sum_univ_two] using! e
  have m := same G h inside (g := Symmetry.ofLocalPerm g) eq
  have s := finite_sum A h inside (fun k => copy δ(i,t) (l k))
  have d := (copy_law A h inside δ(i,t)).sum l l.injective (k := 1) (by simp)
  rw [Fintype.card_fin,Nat.cast_ofNat] at d
  have e' := Tower.read_scale A inside h δ(i,t) (Real.sqrt 2)
  rw [Finsupp.smul_single,smul_eq_mul] at e'
  exact m.trans (((IdentDistrib.of_ae_eq m.aemeasurable_snd s).trans d).trans
    (IdentDistrib.of_ae_eq (h.measurable _).aemeasurable e').symm)

theorem equal_alphabet (size : i.1 = j.1) :
    Tendsto (fun k => ∫ ω, ‖L(i,t,k,ω) - L(j,t,k,ω)‖ ∂P) atTop (𝓝 0) := by
  by_cases e : i = j
  · simp [e]
  refine scale_equality A h inside top bot e t t t t
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) (by ring) (by ring) ?_ ?_
  · exact ((site_law A h inside _ size).comp Real.measurable_cos).integral_eq
  exact ((double_law A h inside e t size).comp Real.measurable_cos).integral_eq

end HeightGeometry.Frame
