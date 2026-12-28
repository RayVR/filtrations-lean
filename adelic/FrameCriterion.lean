import FrameFactors

/-!
# The determinant criterion for the unit disc

For a projective matrix the largest squared absolute value of
an entry is at least the absolute value of its determinant.
Equality is independent of the representative. Test equality
after removal of an integral frame of unit determinant.
-/
open NumberField IsDedekindDomain Filter Topology ParabolicBundle
open LimitBundleFiltration FiltrationCone CatZeroCone CatZeroCone.Ultralimit
open IsDedekindDomain.HeightOneSpectrum
open scoped NNReal

open Matrix
open scoped MatrixGroups
namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] (𝔭 : HeightOneSpectrum (𝓞 F))

local notation "ν" => 𝔭.valuation F
local notation "σ₀" => 𝔭.toResidue
local notation "incl" => algebraMap (𝓞 F) F

variable {A : FiltrationCone F} {Ω : LimitBundleFiltration A} {a b c d : F}

local notation "Frame" => GL (Fin 2) F
/-- The entry bound is invariant under scalar multiplication of the matrix
by a nonzero field element. -/
def integralFrame (G : Frame) : Prop := ∀ i j : Fin 2, ν (G i j) ^ 2 ≤ ν G.val.det

local notation "boundedFrame" G:max => integralFrame 𝔭 G

private theorem bounded_mul (B G : Frame) (unit : ν G.val.det = 1)
    (small : ∀ i j, ν (G i j) ≤ 1) (h : boundedFrame B) : boundedFrame (B*G) := by
  intro i j
  rw [GeneralLinearGroup.coe_mul,det_mul,map_mul,unit,mul_one,Matrix.mul_apply,Fin.sum_univ_two]
  have le (l : Fin 2) : ν (B i l * G l j)^2 ≤ ν B.val.det := by
    rw [map_mul]
    exact (pow_le_pow_left₀ zero_le (mul_le_of_le_one_right zero_le (small l j)) 2).trans
      (h i l)
  refine (pow_le_pow_left₀ zero_le ((ν).map_add _ _) 2).trans ?_
  rcases le_total (ν (B i 0 * G 0 j)) (ν (B i 1 * G 1 j)) with l|l
  · rw [max_eq_right l]
    exact le 1
  rw [max_eq_left l]
  exact le 0

/-- The entry bound is invariant under an integral change of frame with
invertible reduction. -/
theorem bounded_equiv (γ G : Frame) (T : Matrix (Fin 2) (Fin 2) (𝓞 F))
    (H : GL (Fin 2) 𝔽̄_[𝔭.p]) (up : T.map incl = G.val) (down : T.map σ₀ = H.val) :
    boundedFrame γ ↔ boundedFrame (γ * G⁻¹) := by
  have unit : ν G.val.det = 1 := by
    have nz : σ₀ T.det ≠ 0 := by
      rw [RingHom.map_det,show (σ₀).mapMatrix T = H.val from down]
      exact H.det_ne_zero
    rw [← up,show (T.map incl).det = incl T.det from ((incl).map_det T).symm,
      valuation_of_algebraMap,intValuation_eq_one_iff,← 𝔭.ker_toResidue]
    exact nz
  have small (i j) : ν (G i j) ≤ 1 := by
    rw [← up,Matrix.map_apply]
    exact 𝔭.valuation_le_one (T i j)
  constructor
  · apply bounded_mul 𝔭 γ G⁻¹
    · rw [GeneralLinearGroup.coe_inv,det_nonsing_inv,Ring.inverse_eq_inv,map_inv₀,unit,inv_one]
    intro i j
    rw [GeneralLinearGroup.coe_inv,Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,
      Ring.inverse_eq_inv,map_mul,map_inv₀,unit,inv_one,one_mul,adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp [small]
  intro h
  simpa only [inv_mul_cancel_right] using bounded_mul 𝔭 (γ*G⁻¹) G unit small h

/-- In an upper triangular frame equality means precisely that the image
of the unit disc has radius one and centre of absolute value at most one. -/
theorem upper_criterion (B : Frame) (low : B 1 0 = 0) :
    boundedFrame B ↔ ν (B 0 0 / B 1 1) = 1 ∧ ν (B 0 1 / B 1 1) ≤ 1 := by
  have units : B 0 0 ≠ 0 ∧ B 1 1 ≠ 0 := by simpa [Matrix.det_fin_two,low] using B.det_ne_zero
  have pr := (ν).pos_iff.mpr units.1
  have ps := (ν).pos_iff.mpr units.2
  have det : ν B.val.det = ν (B 0 0) * ν (B 1 1) := by simp [Matrix.det_fin_two,low]
  rw [map_div₀,map_div₀,div_eq_one_iff_eq ps.ne',div_le_one₀ ps]
  constructor
  · intro h
    have eq : ν (B 0 0) = ν (B 1 1) := by
      have l := h 0 0
      have r := h 1 1
      rw [det,sq] at l r
      exact le_antisymm ((mul_le_mul_iff_right₀ pr).mp l) (le_of_mul_le_mul_right r ps)
    have mid := h 0 1
    rw [det,eq,← sq] at mid
    exact ⟨eq,(pow_le_pow_iff_left₀ zero_le zero_le (by decide : (2:ℕ) ≠ 0)).mp mid⟩
  rintro ⟨eq,le⟩ i j
  rw [det,eq,← sq]
  apply pow_le_pow_left₀ zero_le
  fin_cases i <;> fin_cases j <;> simp [low,eq,le]

end JetGeometry
