import DiscIndependence

/-!
# Projective frames and affine discs

Choose an integral frame G whose second row is proportional
to the second row of a given frame γ, with determinant a unit
at the prime. Then γ G⁻¹ is upper triangular. This is the
two-dimensional Iwasawa decomposition in projective coordinates.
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

private theorem slope_pair (x y : F) (hy : y ≠ 0) (le : ν x ≤ ν y) :
    ∃ u w : 𝓞 F, incl w ≠ 0 ∧ σ₀ w ≠ 0 ∧ x * incl w = y * incl u := by
  obtain ⟨u,w,eq⟩ := 𝔭.exists_primeCompl_mul_eq_of_integer (x/y)
    (by rw [map_div₀,div_le_one₀ ((ν).pos_iff.mpr hy)]; exact le)
  have nw : σ₀ w ≠ 0 := by
    rw [Ne,← RingHom.mem_ker,𝔭.ker_toResidue]
    exact w.prop
  refine ⟨u,w,RingOfIntegers.coe_ne_zero_iff.mpr (fun h => nw (by rw [h,map_zero])),nw,?_⟩
  rw [← eq]
  field_simp

/-- Normalize the bottom row and complete it to an integral frame. -/
theorem frame_row (γ : GL (Fin 2) F) :
    ∃ (T : Matrix (Fin 2) (Fin 2) (𝓞 F)) (G : GL (Fin 2) F) (H : GL (Fin 2) 𝔽̄_[𝔭.p]),
      T.map incl = G.val ∧ T.map σ₀ = H.val ∧ γ 1 0 * G 1 1 = γ 1 1 * G 1 0 := by
  have nonzero (h : γ 1 0 = 0) (k : γ 1 1 = 0) : False :=
    γ.det_ne_zero (by simp [Matrix.det_fin_two,h,k])
  rcases le_total (ν (γ 1 0)) (ν (γ 1 1)) with le | le
  · have nz : γ 1 1 ≠ 0 := by
      intro h
      exact nonzero (by simpa [h] using le) h
    obtain ⟨u,w,hw,nw,eq⟩ := slope_pair 𝔭 (γ 1 0) (γ 1 1) nz le
    let T : Matrix (Fin 2) (Fin 2) (𝓞 F) := !![1,0;u,w]
    have up : (T.map incl).det ≠ 0 := by simpa [T,Matrix.det_fin_two] using hw
    have down : (T.map σ₀).det ≠ 0 := by simpa [T,Matrix.det_fin_two] using nw
    exact ⟨T,GeneralLinearGroup.mkOfDetNeZero _ up,GeneralLinearGroup.mkOfDetNeZero _ down,
      rfl,rfl,eq⟩
  have nz : γ 1 0 ≠ 0 := by
    intro h
    exact nonzero h (by simpa [h] using le)
  obtain ⟨u,w,hw,nw,eq⟩ := slope_pair 𝔭 (γ 1 1) (γ 1 0) nz le
  let T : Matrix (Fin 2) (Fin 2) (𝓞 F) := !![0,1;w,u]
  have up : (T.map incl).det ≠ 0 := by simpa [T,Matrix.det_fin_two] using hw
  have down : (T.map σ₀).det ≠ 0 := by simpa [T,Matrix.det_fin_two] using nw
  exact ⟨T,GeneralLinearGroup.mkOfDetNeZero _ up,GeneralLinearGroup.mkOfDetNeZero _ down,
    rfl,rfl,eq.symm⟩

omit [NumberField F] in
/-- Two frames with proportional bottom rows differ by an affine transformation. -/
theorem affine_factor (γ G : GL (Fin 2) F) (row : γ 1 0 * G 1 1 = γ 1 1 * G 1 0) :
    let B := γ * G⁻¹
    B 1 0 = 0 ∧ ∃ nb : B 0 0 / B 1 1 ≠ 0, ∀ s, RationalMap.mobius γ s =
      affineLine (B 0 1 / B 1 1) _ nb (RationalMap.mobius G s) := by
  classical
  let B := γ * G⁻¹
  have eq : B * G = γ := inv_mul_cancel_right γ G
  have low : B 1 0 = 0 := by
    rw [← eq] at row
    simp only [GeneralLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two] at row
    apply (mul_eq_zero.mp (show B 1 0 * G.val.det = 0 from ?_)).resolve_right G.det_ne_zero
    rw [Matrix.det_fin_two]
    linear_combination row
  have units : B 0 0 ≠ 0 ∧ B 1 1 ≠ 0 := by simpa [Matrix.det_fin_two,low] using B.det_ne_zero
  refine ⟨low,div_ne_zero units.1 units.2,fun s => ?_⟩
  change RationalMap.mobius γ s =
    affineLine (B 0 1 / B 1 1) (B 0 0 / B 1 1) _ (RationalMap.mobius G s)
  conv_lhs => rw [← eq]
  rw [RationalMap.mobius_apply,RationalMap.mobius_apply,mul_smul]
  cases G • s with
  | infty => simp [affineLine,RationalMap.mobius_apply,OnePoint.smul_infty_eq_ite,low]
  | coe t =>
    rw [affineLine_finite,OnePoint.smul_some_eq_ite]
    simp [low,units.2,add_div,div_mul_eq_mul_div]

end JetGeometry
