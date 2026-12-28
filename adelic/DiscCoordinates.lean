import New.Lift.Pencil.Reduction

/-!
# Integral relative coordinates for distinct discs

For a chart bT + a use the closed disc of centre a and radius
|b|. Normalize the three coefficients of a relative coordinate
by the largest of their absolute values. Only denominators that
are units at the chosen prime remain. Clear all of them at once.
-/
open NumberField IsDedekindDomain Filter Topology ParabolicBundle
open LimitBundleFiltration FiltrationCone CatZeroCone CatZeroCone.Ultralimit
open IsDedekindDomain.HeightOneSpectrum
open scoped NNReal

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] (𝔭 : HeightOneSpectrum (𝓞 F))

local notation "ν" => 𝔭.valuation F
local notation "σ₀" => 𝔭.toResidue
local notation "incl" => algebraMap (𝓞 F) F

/-- Clear three denominators at once. A normalized coefficient has zero residue
exactly when its absolute value is below the largest absolute value. -/
theorem normalize_three (x y z : F) (hz : z ≠ 0) :
    ∃ u v w : 𝓞 F, incl w ≠ 0 ∧ incl u = incl w * (x / z) ∧ incl v = incl w * (y / z) ∧
      (σ₀ u = 0 ↔ ν x < max (ν x) (max (ν y) (ν z))) ∧
      (σ₀ v = 0 ↔ ν y < max (ν x) (max (ν y) (ν z))) ∧
      (σ₀ w = 0 ↔ ν z < max (ν x) (max (ν y) (ν z))) := by
  let R := max (ν x) (max (ν y) (ν z))
  have hxR : ν x ≤ R := le_max_left ..
  have hyR : ν y ≤ R := le_max_of_le_right (le_max_left ..)
  have hzR : ν z ≤ R := le_max_of_le_right (le_max_right ..)
  obtain ⟨m,hm⟩ : ∃ m : F, ν m = R := by
    rcases le_total (ν x) (max (ν y) (ν z)) with h|h
    · rcases le_total (ν y) (ν z) with h'|h'
      · exact ⟨z,by simp [R,max_eq_right h,max_eq_right h']⟩
      · exact ⟨y,by simp [R,max_eq_right h,max_eq_left h']⟩
    exact ⟨x,(max_eq_left h).symm⟩
  have hmpos : 0 < ν m := ((ν).pos_iff.mpr hz).trans_le (hzR.trans_eq hm.symm)
  have int (a : F) (b : ν a ≤ R) : ν (a / m) ≤ 1 := by
    rw [map_div₀,div_le_one₀ hmpos,hm]
    exact b
  obtain ⟨a,d,ha⟩ := 𝔭.exists_primeCompl_mul_eq_of_integer _ (int x hxR)
  obtain ⟨b,f,hb⟩ := 𝔭.exists_primeCompl_mul_eq_of_integer _ (int y hyR)
  obtain ⟨c,g,hc⟩ := 𝔭.exists_primeCompl_mul_eq_of_integer _ (int z hzR)
  let D := incl d * incl f * incl g
  have unit (s : 𝔭.asIdeal.primeCompl) : ν (incl s) = 1 := by
    rw [valuation_of_algebraMap,intValuation_eq_one_iff]
    exact s.prop
  have hD : ν D = 1 := by simp only [D,map_mul,unit,one_mul]
  have h₁ : incl (a*f.val*g.val) = x/m * D := by
    simp only [map_mul,← ha,D,mul_assoc]
  have h₂ : incl (b*d.val*g.val) = y/m * D := by
    simp only [map_mul,← hb,D]
    ring
  have h₃ : incl (c*d.val*f.val) = z/m * D := by
    simp only [map_mul,← hc,D]
    ring
  have zero (s : 𝓞 F) (t : F) (eq : incl s = t/m * D) :
      σ₀ s = 0 ↔ ν t < R := by
    rw [← RingHom.mem_ker,𝔭.ker_toResidue,← 𝔭.valuation_lt_one_iff_mem (K := F)]
    change ν (incl s) < 1 ↔ ν t < R
    rw [eq,map_mul,hD,mul_one,map_div₀,div_lt_one₀ hmpos,hm]
  refine ⟨_,_,_,?_,?_,?_,zero _ _ h₁,zero _ _ h₂,zero _ _ h₃⟩
  · rw [h₃]
    exact mul_ne_zero (div_ne_zero hz ((ν).pos_iff.mp hmpos))
      ((ν).ne_zero_iff.mp (hD.trans_ne one_ne_zero))
  · rw [h₁,h₃]
    field_simp
  · rw [h₂,h₃]
    field_simp

/-- Each relative coordinate has an integral expression. Either its denominator
vanishes on reduction or its target disc has strictly larger radius. -/
theorem disc_coordinates (x y z : F) (hz : z ≠ 0) (diff : ν x = ν z → ν z < ν y) :
    ∃ u v w : 𝓞 F, incl w ≠ 0 ∧ incl u = incl w * (x / z) ∧ incl v = incl w * (y / z) ∧
      (σ₀ w = 0 → σ₀ u ≠ 0 ∨ σ₀ v ≠ 0) ∧ (σ₀ w ≠ 0 → ν x < ν z ∧ σ₀ u = 0) := by
  obtain ⟨u,v,w,hw,hu,hv,eu,ev,ew⟩ := normalize_three 𝔭 x y z hz
  refine ⟨u,v,w,hw,hu,hv,?_,?_⟩
  · intro zero
    by_contra! h
    have h₁ := eu.mp h.1
    have h₂ := ev.mp h.2
    have h₃ := ew.mp zero
    exact (lt_irrefl _) (max_lt h₁ (max_lt h₂ h₃))
  · intro unit
    have le := le_of_not_gt (mt ew.mpr unit)
    have xz : ν x ≤ ν z := (max_le_iff.mp le).1
    have yz := (max_le_iff.mp (max_le_iff.mp le).2).1
    have lt := lt_of_le_of_ne xz fun eq => (diff eq).not_ge yz
    exact ⟨lt,eu.mpr (lt.trans_le (le_max_of_le_right (le_max_right ..)))⟩

/-- Arbitrarily large exponents fix every residue of an algebraic integer. -/
theorem residue_exponents :
    ∃ q : ℕ, 1 < q ∧ ∀ (n : ℕ) (t : 𝓞 F), (σ₀ t)^(q^n) = σ₀ t := by
  let := Ideal.Quotient.field 𝔭.asIdeal
  let := Fintype.ofFinite (𝓞 F ⧸ 𝔭.asIdeal)
  let := ZMod.algebra (𝓞 F ⧸ 𝔭.asIdeal) 𝔭.p
  refine ⟨Fintype.card (𝓞 F ⧸ 𝔭.asIdeal),Fintype.one_lt_card,fun n t => ?_⟩
  unfold HeightOneSpectrum.toResidue
  rw [RingHom.comp_apply,← map_pow,FiniteField.pow_card_pow]

end JetGeometry
