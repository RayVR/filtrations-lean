import BlockComparisonLaw
import PowerComparison
import UniformProfile

/-!
# The marginal law is independent of the alphabet after normalization

The factor for a site with q symbols is the square root
of its entropy relative to the reference site.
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
local notation "bits(" S ")" => (Finsupp.indicator S (fun _ _ => (1:ℝ)))
local notation "cellLaw(" i "," t ")" => (∫ ω, Real.cos (t * r(cell(i)) ω) ∂P)
local notation "readCos(" ξ "," t ")" => (∫ ω, Real.cos (t * r(ξ) ω) ∂P)
local notation "g₀(" i ")" => (Real.log (PNat.val (Prod.fst (i : Site))))

omit h inside top bot in
theorem log_site_nonneg (i : Site) : 0 ≤ g₀(i) :=
  Real.log_nonneg (Nat.one_le_cast.mpr i.1.pos)

theorem alphabet_cos (i j : Site) (pos : 0 < g₀(j)) :
    cellLaw(i,t) = cellLaw(j,(t * Real.sqrt (g₀(i)/g₀(j)))) :=
  Entropy.powers_identify (log_site_nonneg i) pos
    (integral_nonneg (fun ω => abs_nonneg (r(cell(j)) ω)) (μ := P))
    (fun t => cellLaw(i,t)) (fun t => cellLaw(j,t))
    (cos_change A h inside top bot j)
    (fun u => powers_cos A h inside top bot u i j) t

omit top bot in
theorem same_card (S T : Finset Site) (e : Fintype.card (Pattern S) = Fintype.card (Pattern T)) :
    IdentDistrib r(bits(S)) r(bits(T)) P P := by
  let u := Fintype.equivOfCardEq e.symm
  obtain ⟨g,d⟩ := (uniform_pattern S).exists_smul_eq
    ((uniform_pattern T).comp (IsBalanced.of_bijective u.bijective))
  have eq : Setoid.ker (g • pattern S) = Setoid.ker ((1:LocalPerm) • pattern T) := by
    rw [d,one_smul]
    apply Setoid.ext
    intro x y
    exact u.injective.eq_iff
  have k := Observations.same_block eq
  rw [one_smul] at k
  exact (same G h inside (g := Symmetry.ofLocalPerm g)
    (ξ := bits(S)) (η := bits(T)) k).symm

theorem block_to_site (S : Finset Site) (j : Site) (pos : 0 < g₀(j)) :
    readCos(bits(S),t) =
      cellLaw(j,(t * Real.sqrt (Real.log (Fintype.card (Pattern S))/g₀(j)))) := by
  let b : Site := (⟨Fintype.card (Pattern S),Fintype.card_pos⟩,0)
  have u : Fintype.card (Pattern S) = Fintype.card (Pattern {b}) := by
    simp [Pattern,Fintype.card_pi,Discrete.Symbol,ZMod.card,b]
  have eq := ((same_card A h inside S {b} u).comp
    (u := fun x => Real.cos (t*x)) (by fun_prop)).integral_eq
  refine eq.trans ?_
  change readCos(bits({b}),t) = _
  rw [block_cos A h inside top bot {b} b (by simp),Finset.card_singleton,
    Nat.cast_one,Real.sqrt_one,mul_one]
  exact alphabet_cos A h inside top bot t b j pos

include ij in
theorem pair_to_site (pos : 0 < g₀(j)) :
    C(δ(i,t)+δ(j,t)) = cellLaw(j,(t * Real.sqrt ((g₀(i)+g₀(j))/g₀(j)))) := by
  classical
  have u : Real.log (Fintype.card (Pattern {i,j})) = g₀(i)+g₀(j) := by
    rw [← Entropy.uniform_entropy (uniform_pattern {i,j}),← ModP.norm_info_sq
      (X := FiltrationCone.mk A) (dependsOnFinite_pattern _),ModP.info_pattern,Entropy.block_size]
    simp [ij]
  have v : t • bits({i,j}) = δ(i,t)+δ(j,t) := by
    ext a
    by_cases e : a = i
    · subst a
      simp [Finsupp.indicator_apply,ij]
    by_cases f : a = j
    · subst a
      simp [Finsupp.indicator_apply,Ne.symm ij]
    simp [Finsupp.indicator_apply,e,f]
  rw [← u,← block_to_site A h inside top bot t {i,j} j pos,← v]
  apply integral_congr_ae
  filter_upwards [Tower.read_scale A inside h bits({i,j}) t] with ω e
  rw [e]

end HeightGeometry.Frame
