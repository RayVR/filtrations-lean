import Lib.NumberField.Approximation.Covering
import Lib.NumberField.Prime.Weight

/-!
# A small element of each prime power

The logarithm of the house can exceed the normalized
log norm of the ideal by a field constant. Extra prime
factors are harmless for the height estimate.
-/

noncomputable section
open NumberField IsDedekindDomain Function Real
open scoped House
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F]

theorem ideal_representative (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    ∃ u : 𝓞 F, u ≠ 0 ∧ u ∈ v.asIdeal ^ n ∧
      house (u : F) ≤ exp ((n:ℝ) * v.normalizedLogNorm + |logDegreeRootDiscr F|) := by
  classical
  let h := (n:ℝ) * v.normalizedLogNorm + |logDegreeRootDiscr F|
  let δ := ({Place.finite v} : Set (Place F)).indicator Place.valueGroupStep
  have finite : HasFiniteSupport δ :=
    (Set.finite_singleton _).subset Set.support_indicator_subset
  have mean : placeAverage δ = v.normalizedLogNorm := by
    unfold δ
    rw [placeAverage_indicator_valueGroupStep]
    have s : {u : HeightOneSpectrum (𝓞 F) | Place.finite u ∈ ({Place.finite v} : Set (Place F))} =
        (({v} : Finset _) : Set _) := by ext; simp
    rw [s,truncatedCount_coe,Finset.sum_singleton]
    rfl
  let r := fun w : Place F => w.arch * h - (n:ℝ) * δ w
  have supp : HasFiniteSupport r := by unfold r; fun_prop
  have mem (w : Place F) : r w ∈ w.valueGroup := by
    apply w.valueGroup.sub_mem (w.arch_mul_mem h)
    rw [← nsmul_eq_mul]
    apply w.valueGroup.nsmul_mem
    simp only [δ,Set.indicator]
    split <;> simp
  have vol : logDegreeRootDiscr F ≤ placeAverage r := by
    unfold r
    rw [placeAverage_sub]
    simp only [placeAverage_const_mul,mean]
    rw [show placeAverage (fun w : Place F => w.arch * h) = h by simp]
    unfold h
    linarith only [le_abs_self (logDegreeRootDiscr F)]
  obtain ⟨c,ne,small⟩ := exists_ne_zero_abs_le_exp supp mem vol
  have top (w : Place F) : w.abs c ≤ exp (w.arch * h) := by
    refine (small w).trans (exp_le_exp.mpr (sub_le_self _
      (mul_nonneg (Nat.cast_nonneg n) ?_)))
    exact Set.indicator_nonneg (fun w _ => w.valueGroupStep_nonneg) w
  obtain ⟨intg,cap⟩ := isIntegral_and_house_le_iff.mpr top
  let u : 𝓞 F := ⟨c,intg⟩
  have nz : u ≠ 0 := fun e => ne (congrArg (fun x : 𝓞 F => (x:F)) e)
  refine ⟨u,nz,(v.le_ord_iff_mem_pow (K := F) nz).mp ?_,cap⟩
  have ord := small (Place.finite v)
  rw [Place.abs_finite_eq_exp v ne,exp_le_exp] at ord
  simp only [r,Place.arch_finite,Nat.cast_zero,zero_mul,zero_sub,δ,
    Set.indicator_of_mem (Set.mem_singleton _),neg_le_neg_iff] at ord
  have le := le_of_mul_le_mul_right ord (Place.valueGroupStep_finite_pos v)
  change (n:ℤ) ≤ v.ord c
  exact_mod_cast le

end JetGeometry
