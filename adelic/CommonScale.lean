import AlphabetLaw

/-!
# The normalized scales agree on different alphabets

The law for a site of size q transfers to a site of size r
with multiplier √(log q / log r). The law for the product
alphabet then gives equality in the convexity bound.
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
theorem combine_scales {a b : ℝ} (pa : 0 < a) (pb : 0 < b) :
    ∃ w : ℝ, w^2 = 2*(a/(a+b)) ∧ w^2 = 2*(b/(a+b))*(Real.sqrt (a/b))^2 ∧
      w*Real.sqrt ((a+b)/b) = Real.sqrt 2 * Real.sqrt (a/b) := by
  refine ⟨Real.sqrt (2*(a/(a+b))),Real.sq_sqrt (by positivity),?_,?_⟩
  · rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp
  rw [← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

private theorem positive_scale (i j : Site) (pa : 0 < g₀(i)) (pos : 0 < g₀(j)) :
    Tendsto (fun k => ∫ ω, ‖L(i,t,k,ω) -
      L(j,(t * Real.sqrt (g₀(i)/g₀(j))),k,ω)‖ ∂P) atTop (𝓝 0) := by
  by_cases e : i = j
  · subst i
    simp [div_self pos.ne']
  have hy : C(δ(j,(Real.sqrt 2*(t*Real.sqrt (g₀(i)/g₀(j)))))) = C(δ(i,(Real.sqrt 2*t))) := by
    rw [cos_single A h inside,cos_single A h inside,
      alphabet_cos A h inside top bot (Real.sqrt 2*t) i j pos,mul_assoc]

  obtain ⟨w,p,q,r⟩ := combine_scales pa pos
  have total : 0 < g₀(i)+g₀(j) := add_pos pa pos
  refine scale_equality A h inside top bot e t (t*Real.sqrt (g₀(i)/g₀(j))) (w*t) (w*t)
    (div_pos pa total) (div_pos pos total)
    (by rw [← add_div,div_self total.ne']) (by rw [mul_pow,p])
    (by rw [mul_pow,q,mul_pow t]; ring) hy ?_
  rw [pair_to_site A h inside top bot e _ pos,cos_single A h inside,
    alphabet_cos A h inside top bot (Real.sqrt 2*t) i j pos,
    mul_comm w t,mul_assoc,r]
  rw [mul_left_comm,← mul_assoc (Real.sqrt 2) t]

theorem common_scale (i j : Site) (pos : 0 < g₀(j)) :
    Tendsto (fun k => ∫ ω, ‖L(i,t,k,ω) -
      L(j,(t * Real.sqrt (g₀(i)/g₀(j))),k,ω)‖ ∂P) atTop (𝓝 0) := by
  rcases (log_site_nonneg i).eq_or_lt with z|pa
  · have e : i ≠ j := by rintro rfl; exact pos.ne z
    have y (v) : C(δ(i,v)) = C(δ(j,0)) := by
      rw [cos_single A h inside,cos_single A h inside,
        alphabet_cos A h inside top bot v i j pos,← z,zero_div,Real.sqrt_zero,mul_zero]
    rw [← z,zero_div,Real.sqrt_zero,mul_zero]
    refine scale_equality A h inside top bot e t 0 t 0
      (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2)
      (by norm_num) (by ring) (by ring) ?_ ?_
    · rw [mul_zero,y]
    rw [Finsupp.single_zero,add_zero,y t,y]
  exact positive_scale A h inside top bot t i j pa pos

end HeightGeometry.Frame
