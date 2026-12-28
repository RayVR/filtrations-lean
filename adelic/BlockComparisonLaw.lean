import AlphabetDistance
import TransportedLaw
import RadialLaw

/-!
# Compare score laws on two alphabets by their powers

A block of m sites gives a factor √m in the characteristic
function. The error depends only on the difference of the
entropies of the two blocks.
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
open ModP ModP.EntropyCone

omit h inside top bot in
theorem alphabet_block (i : Site) (m : ℕ) :
    ∃ S : Finset Site, S.card = m ∧ (∀ j ∈ S, j.1 = i.1) ∧
      Real.log (Fintype.card (Pattern S)) = m * g₀(i) := by
  let e : ℕ ↪ Site := ⟨(i.1,·),Prod.mk_right_injective _⟩
  let S := (Finset.range m).map e
  have size (j) (hj : j ∈ S) : j.1 = i.1 := by
    obtain ⟨_,_,rfl⟩ := Finset.mem_map.mp hj
    rfl
  have card : S.card = m := by simp [S]
  refine ⟨S,card,size,?_⟩
  unfold Pattern
  rw [Fintype.card_pi,Nat.cast_prod,Real.log_prod (fun j _ => by positivity)]
  have eq (j : S) : Real.log (Fintype.card (Discrete.Symbol j.val)) = g₀(i) := by
    simp [Discrete.Symbol,ZMod.card,size j.val j.property]
  simp only [eq,Finset.sum_const,Finset.card_univ,Fintype.card_coe,card,nsmul_eq_mul]

theorem powers_cos (i j : Site) (m n : ℕ) :
    |cellLaw(i,(t * Real.sqrt m)) - cellLaw(j,(t * Real.sqrt n))| ≤
      |t| * (2 * Real.sqrt (Real.log 2 + |(m:ℝ) * g₀(i) - (n:ℝ) * g₀(j)|)) := by
  obtain ⟨S,p,r,a⟩ := alphabet_block i m
  obtain ⟨T,q,s,b⟩ := alphabet_block j n
  obtain ⟨g,l,f⟩ := Entropy.coupled_distance (FiltrationCone.mk A)
    (uniform_pattern S) (uniform_pattern T)
  rw [info_pattern,info_pattern,smul_point,smul_point,a,b] at f
  have eq := transported_cos A h inside bits(S) bits(T) g l t
  rw [block_cos A h inside top bot S i r,block_cos A h inside top bot T j s,p,q] at eq
  exact eq.trans (mul_le_mul_of_nonneg_left f (abs_nonneg _))

theorem cos_change (i : Site) (t u : ℝ) :
    |cellLaw(i,t) - cellLaw(i,u)| ≤ |t-u| * ∫ ω, |r(cell(i)) ω| ∂P := by
  have m := h.measurable (A.filtration (ofCoeffs cell(i)))
  have ix := h.integrable (inside cell(i)) (one G) top bot
  rw [← integral_sub (cos_int (m.const_mul t)) (cos_int (m.const_mul u)),← integral_const_mul]
  refine (abs_integral_le_integral_abs ..).trans (integral_mono
    ((cos_int (m.const_mul t)).sub (cos_int (m.const_mul u))).abs
    (ix.abs.const_mul _) (fun ω => ?_))
  rw [← abs_mul,sub_mul]
  exact Real.abs_cos_sub_cos_le _ _

end HeightGeometry.Frame
