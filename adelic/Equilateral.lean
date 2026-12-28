import ParityPerimeter

/-!
# A single triangle detects the ordinary Gaussian law

Use three different binary sites. The coefficients place the
vertices on perpendicular axes at distance one from each other.
-/

noncomputable section
open NumberField MeasureTheory Gaussian Discrete Discrete.PartitionProfile
open scoped NNReal
namespace HeightGeometry.Tower
open Branch
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F) (d : ℕ+)
  (g : LocalPerm) (ρ : ProbabilityMeasure ℝ≥0) (law : FrameLaw A (Frame.rescaled ρ))
local notation "T" => (Unit ⊕ Unit)
local notation "V" => (Site →₀ ℝ)
local notation "W" => ((Site →₀ ℝ) × ℝ)
local notation "pair₀(" x "," y ")" => (pairOf ((x:V),(0:ℝ)) ((y:V),(0:ℝ)))
local notation "ratio" => (∫ v : ℝ≥0, Real.sqrt (v:ℝ) ∂ρ)
local notation "q(" ξ ")" => (Real.sqrt (siteVariance ξ))
local notation "row(" J ")" => (Matrix.of fun (_ : Unit) (_ : J) => (1:𝓞 F))
local notation "pair₁(" x "," y ")" =>
  (arithmeticSweep A row(T) d (fun _ => g) pair₀(x,y))
local notation "f₀(" x ")" => (frame g (x,(0:ℝ)))
variable (x y : V) (z : Fin 3 → V)
local notation "pts(" z ")" => (fun j : Fin 3 => (z j,(0:ℝ)))
local notation "edge(" z "," i "," j ")" => q((z i - z j))
local notation "per(" z ")" => (edge(z,0,1)+edge(z,1,2)+edge(z,2,0))
local notation "q₀" => (Real.sqrt (2*Real.pi))
local notation "three(" A "," z ")" =>
  (arithmeticSweep A row(Fin 3) d (fun _ => g) pts(z))
local notation "bits(" A "," z ")" =>
  (q₀/2 * (arithmeticSweep A row(Fin 3) 2 (fun _ => g) pts(z) / Real.log 2))
local notation "site(" i ")" => (((2:ℕ+),Fin.val (i : Fin 3)):Site)
local notation "c" => (Real.sqrt (2 * Real.log 2))⁻¹
local notation "unit₃" => (fun i : Fin 3 => Finsupp.single site(i) c)

theorem unit_side {i j : Fin 3} (h : i ≠ j) :
    Real.sqrt (siteVariance (unit₃ i - unit₃ j)) = 1 := by
  have ne : site(i) ≠ site(j) := fun e => h (Fin.ext (Prod.mk.inj e).2)
  have s : (unit₃ i - unit₃ j).support ⊆ {site(i),site(j)} := by
    refine Finsupp.support_sub.trans ?_
    simpa only [Finset.singleton_union] using
      (Finset.union_subset_union Finsupp.support_single_subset Finsupp.support_single_subset :
        (unit₃ i).support ∪ (unit₃ j).support ⊆ {site(i)} ∪ {site(j)})
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [siteVariance,Finsupp.sum_of_support_subset _ s _ (by simp),Finset.sum_pair ne]
  simp only [Finsupp.sub_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne ne,
    Finsupp.single_eq_of_ne ne.symm,zero_sub,sub_zero,neg_sq,inv_pow,
    Real.sq_sqrt (by positivity : 0 ≤ 2*Real.log 2)]
  change Real.sqrt ((2*Real.log 2)⁻¹ * Real.log (2:ℕ) + (2*Real.log 2)⁻¹ * Real.log (2:ℕ)) = 1
  rw [Nat.cast_ofNat,show (2*Real.log 2)⁻¹ * Real.log 2 + (2*Real.log 2)⁻¹ * Real.log 2 = 1 by
    field_simp; ring,Real.sqrt_one]

theorem unit_perimeter : per(unit₃) = 3 := by
  rw [unit_side (by decide : (0:Fin 3) ≠ 1),unit_side (by decide : (1:Fin 3) ≠ 2),
    unit_side (by decide : (2:Fin 3) ≠ 0)]
  norm_num

theorem equilateral_rigidity :
    0 < bits(A,unit₃) ∧ bits(A,unit₃) ≤ 3/2 ∧
      (bits(A,unit₃) = 3/2 ↔ FrameLaw A SiteLaw.law) := by
  simpa only [unit_perimeter] using
    perimeter_rigidity A g unit₃ (by rw [unit_perimeter]; norm_num)

include law in
theorem equilateral_error :
    3/2 - bits(A,unit₃) = 3/4 * ∫ v : ℝ≥0, (Real.sqrt (v:ℝ) - 1)^2 ∂ρ := by
  rw [parity_perimeter A g ρ law,unit_perimeter,(mean_scale A ρ law).2.2.1]
  ring

end HeightGeometry.Tower
