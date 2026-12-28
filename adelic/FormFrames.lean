import TwoCentres
import ScaledTaylor

/-!
# Frames of a tuple of binary forms

A nonsingular integral substitution preserves full norm at
constant weights. For a finite parameter s, write its image
as the ratio t/d. The expansion in the new coordinates at s
and the expansion of F(X,dY) at t give equal digit points.
-/
noncomputable section
open NumberField ModP SpectralMeasure DigitProfile FiltrationCone ParabolicBundle
open LimitBundleFiltration CatZeroCone Discrete Matrix Filter Topology
open scoped NNReal RealInnerProductSpace MatrixGroups

namespace JetGeometry

variable {κ F : Type} [Fintype κ] [DecidableEq κ] [Field F] [NumberField F]
  {P : PolynomialCoords κ} {A : FiltrationCone F} {a : κ → DigitProfile}
  {W : SampleSpace → κ → 𝓞 F} {θ : DigitProfile} {Ω Ψ : LimitBundleFiltration A}

local notation "O" => 𝓞 F
local notation "ι₀" => algebraMap (𝓞 F) F
local notation "Mat" => Matrix (Fin 2) (Fin 2) (𝓞 F)
local notation "Full" V:max => A.HasFullNorm (fun _ => θ) V
local notation "sub" M:max => (fun o => W o ᵥ* P.formAction M)
local notation "Test" V:max => (fun q y b => IsLocalDegreeCondition (A := A) P a V q b y)
local notation "Δ" => P.orbitDegreeBound a
local notation "ρ" => profileNorm a

omit [NumberField F] in
/-- The determinant of the symmetric-power substitution is nonzero as soon
as the original matrix is nonsingular. -/
theorem action_det (P : PolynomialCoords κ) {M : Mat} (nz : M.det ≠ 0) :
    (P.formAction M).det ≠ 0 := by
  have h : (P.formAction M * P.formAction M.adjugate).det ≠ 0 := by
    rw [← map_mul,Matrix.mul_adjugate,show M.det • (1 : Mat) =
      !![M.det,0;0,M.det] from by simp [Matrix.one_fin_two],P.formAction_diagonal,det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (pow_ne_zero _ nz) (pow_ne_zero _ nz)
  rw [det_mul] at h
  exact left_ne_zero_of_mul h

/-- A nonzero determinant suffices, even when it is not an integral unit. -/
theorem form_full (P : PolynomialCoords κ) {M : Mat} (nz : M.det ≠ 0) (full : Full W) :
    Full (fun o => W o ᵥ* P.formAction M) := by
  let L := (P.formAction M).vecMulLinear
  have mat : L.toMatrix' = (P.formAction M)ᵀ := by
    apply Matrix.ext
    intro i j
    change (Pi.single j 1 ᵥ* P.formAction M) i = _
    simp
  have det : L.det ≠ 0 := by
    rw [← LinearMap.det_toMatrix',mat,det_transpose]
    exact action_det P nz
  exact full.linearMap det

/-- Numerator and denominator of the image of a finite parameter. -/
theorem finite_frame {M : Mat} (nz : M.det ≠ 0) (s t d : O)
    (ht : t = M 0 0 * s + M 0 1) (hd : d = M 1 0 * s + M 1 1) (nd : d ≠ 0)
    (full : Full W) (chain : P.IsChain Interlaced a) :
    A.digitPoint a (P.chart (.some s) ∘ sub M) =
      A.digitPoint a (P.chart (.some t) ∘ sub !![1,0;0,d]) := by
  let D : Mat := !![1,0;0,d]
  have det : D.det ≠ 0 := by simp [D,Matrix.det_fin_two,nd]
  let f (z : O) := (frame (.some z)).val
  have unit (z : O) : (f z).det ≠ 0 := by simp [f,val_frame,Matrix.det_fin_two]
  have col (i) : (M * f s) i 1 = (D * f t) i 1 := by
    fin_cases i <;> simp [f,D,ht,hd,Matrix.mul_apply,Fin.sum_univ_two,val_frame,add_comm]
  have monotone : P.IsChain (fun x y => y ≤ x) a := fun i => (chain i).le
  have key := same_column (W := W) (M * f s) (D * f t)
    (by rw [det_mul]; exact mul_ne_zero nz (unit s))
    (by rw [det_mul]; exact mul_ne_zero det (unit t)) col
    (form_full P (by rw [det_mul]; exact mul_ne_zero nz (unit s)) full)
    (form_full P (by rw [det_mul]; exact mul_ne_zero det (unit t)) full) monotone
  simpa only [Function.comp_def,P.chart_apply,vecMul_vecMul,← map_mul] using! key

end JetGeometry
