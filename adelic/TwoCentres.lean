import New.Lift.FullNorm.Interpolation

/-!
# Two Taylor expansions in one coordinate system

For distinct finite s,t, substitute (tX+sY,X+Y) in the binary
form. Relative to the expansion at s, the substitution consists
of a diagonal map followed by a lower triangular map. Both
preserve the digit point for descending profiles. Reversal in
the new coordinates exchanges s and t. No unit assumption on
t−s is needed.
-/

noncomputable section
open NumberField ModP SpectralMeasure DigitProfile FiltrationCone ParabolicBundle
open CatZeroCone Discrete Matrix
open scoped RealInnerProductSpace

namespace JetGeometry

variable {κ : Type} [Fintype κ] {P : PolynomialCoords κ}

private def dilate {R : Type} [CommRing R] (P : PolynomialCoords κ) (r : R) :
    (κ → R) →ₗ[R] κ → R where
  toFun z i := z i * r ^ P.order i
  map_add' z w := by ext; simp [add_mul]
  map_smul' c z := by ext; simp [mul_assoc]

private theorem exchange {R : Type} [CommRing R] (P : PolynomialCoords κ)
    (s t : R) (z : κ → R) :
    let U := P.chart (.some (1 : R))
    let B := P.chart (.infty : OnePoint R)
    let f (s t : R) := B (U (B (dilate P (t-s) (P.chart s z))))
    B (f s t) = f t s := by
  classical
  let u (c : R) := (frame (.some c)).1
  let b := (frame (.infty : OnePoint R)).1
  let d (c : R) : Matrix (Fin 2) (Fin 2) R := !![c,0;0,1]
  have eq : u s * d (t-s) * b * u 1 * b * b = u t * d (s-t) * b * u 1 * b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [u,b,d,val_frame,Matrix.mul_apply,Fin.sum_univ_two]
  have diag (y : κ → R) (c : R) : dilate P c y = y ᵥ* P.formAction (d c) := by
    ext i
    simp [d,dilate,P.formAction_diagonal,Matrix.vecMul_diagonal]
  intro U B f
  simp only [f,U,B,P.chart_apply,diag,vecMul_vecMul,← map_mul]
  exact congrArg (fun m => z ᵥ* P.formAction m) eq

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {W : SampleSpace → κ → 𝓞 F} {γ : DigitProfile} {a : κ → DigitProfile}

local notation "Full" V:max => A.HasFullNorm (fun _ => γ) V
local notation "U" r:max => P.chart (OnePoint.some (r : 𝓞 F))
local notation "B" => P.chart (OnePoint.infty : OnePoint (𝓞 F))

private theorem dilation (full : Full W) {r : 𝓞 F} (ne : r ≠ 0) (P : PolynomialCoords κ) :
    Full (dilate P r ∘ W) ∧
    ∀ a, A.digitPoint a (dilate P r ∘ W) = A.digitPoint a W := by
  classical
  have diag : (dilate P r).toMatrix' = diagonal (fun i => r ^ P.order i) := by
    apply Matrix.ext
    intro i j
    change dilate P r (Pi.single j 1) i = _
    by_cases eq : i = j <;> simp [dilate,eq]
  have det : (dilate P r).det ≠ 0 := by
    rw [← LinearMap.det_toMatrix',diag,det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ne
  refine ⟨full.linearMap det,fun x => A.digitPoint_linearMap full.dependsOnFinite det ?_⟩
  intro i j h
  by_cases eq : i = j
  · exact eq ▸ le_rfl
  exact False.elim (h (by rw [diag]; simp [eq]))

/-- Reversing the binary form has the effect of reversing the
order of the digit profiles. -/
theorem reverse_digits (finite : DependsOnFinite W) :
    A.digitPoint a (B ∘ W) = A.digitPoint (a ∘ P.rev) W := by
  have h := A.digitPoint_comp (a := a ∘ P.rev) P.rev.toEmbedding finite (by simp)
  simpa [Function.comp_def] using h

private theorem lower (full : Full W) (chain : P.IsChain (fun x y => y ≤ x) a) (r : 𝓞 F) :
    A.digitPoint a (B ∘ U r ∘ B ∘ W) = A.digitPoint a W := by
  classical
  have inc : P.IsChain (· ≤ ·) (a ∘ P.rev) := fun m => by
    simpa [Fin.rev_castSucc,Fin.rev_succ] using chain (m.1,m.2.rev)
  have rev : Full (B ∘ W) := full.chart_comp _
  have both : Full (U r ∘ B ∘ W) := rev.chart_comp _
  rw [reverse_digits (P := P) both.dependsOnFinite]
  refine (A.digitPoint_linearMap rev.dependsOnFinite (U r).isUnit_det'.ne_zero
    (P.le_of_chart_ne_zero r inc)).trans ?_
  rw [reverse_digits (P := P) full.dependsOnFinite]
  simp [Function.comp_def]

/-- A single coefficient vector describes the two digit points
for every descending profile. The second expansion uses the
opposite order of the same coefficients. -/
theorem common_chart (full : Full W) {s t : OnePoint (𝓞 F)} (ne : s ≠ t) :
    ∃ Z, Full Z ∧ ∀ a, P.IsChain (fun x y => y ≤ x) a →
      A.digitPoint a (P.chart s ∘ W) = A.digitPoint a Z ∧
      A.digitPoint a (P.chart t ∘ W) = A.digitPoint a (B ∘ Z) := by
  have rev : Full (B ∘ W) := full.chart_comp _
  have twice (Z : SampleSpace → κ → 𝓞 F) : B ∘ B ∘ Z = Z := by
    ext o i
    simp
  have inf (r : 𝓞 F) (a) (h : P.IsChain (fun x y => y ≤ x) a) :
      A.digitPoint a (B ∘ U r ∘ W) = A.digitPoint a (B ∘ W) := by
    simpa only [twice] using lower rev h r
  cases s with
  | infty =>
    cases t with
    | infty => exact (ne rfl).elim
    | coe t =>
      have front : Full (U t ∘ W) := full.chart_comp _
      refine ⟨B ∘ U t ∘ W,front.chart_comp _,fun a h => ⟨(inf t a h).symm,?_⟩⟩
      rw [twice]
  | coe s =>
    cases t with
    | infty => exact ⟨U s ∘ W,full.chart_comp _,fun a h => ⟨rfl,(inf s a h).symm⟩⟩
    | coe t =>
      have diff : s ≠ t := fun eq => ne (congrArg OnePoint.some eq)
      let f (s t : 𝓞 F) := B ∘ U 1 ∘ B ∘ dilate P (t-s) ∘ U s ∘ W
      have good (s t : 𝓞 F) (h : s ≠ t) :
          Full (f s t) ∧ ∀ a, P.IsChain (fun x y => y ≤ x) a →
            A.digitPoint a (f s t) = A.digitPoint a (U s ∘ W) := by
        have front : Full (U s ∘ W) := full.chart_comp _
        obtain ⟨ok,eq⟩ := dilation front (sub_ne_zero.mpr h.symm) P
        have back : Full (B ∘ dilate P (t-s) ∘ U s ∘ W) := ok.chart_comp _
        have both : Full (U 1 ∘ B ∘ dilate P (t-s) ∘ U s ∘ W) := back.chart_comp _
        exact ⟨both.chart_comp _,fun a chain => (lower ok chain 1).trans (eq a)⟩
      have swap : B ∘ f s t = f t s := funext fun o => exchange P s t (W o)
      refine ⟨f s t,(good s t diff).1,fun a h => ⟨((good s t diff).2 a h).symm,?_⟩⟩
      rw [swap]
      exact ((good t s diff.symm).2 a h).symm

/-- Two frames with the same second column give the same digit point.
The first column can change by any amount if the two determinants are nonzero. -/
theorem same_column [DecidableEq κ] (S T : Matrix (Fin 2) (Fin 2) (𝓞 F))
    (hS : S.det ≠ 0) (hT : T.det ≠ 0) (column : ∀ i, S i 1 = T i 1)
    (left : Full (fun o => W o ᵥ* P.formAction S))
    (right : Full (fun o => W o ᵥ* P.formAction T)) (chain : P.IsChain (fun x y => y ≤ x) a) :
    A.digitPoint a (fun o => W o ᵥ* P.formAction S) =
      A.digitPoint a (fun o => W o ᵥ* P.formAction T) := by
  let diag (r : 𝓞 F) : Matrix (Fin 2) (Fin 2) (𝓞 F) := !![r,0;0,1]
  let u := T 0 0 * S 1 0 - T 1 0 * S 0 0
  let rev := (frame (.infty : OnePoint (𝓞 F))).val
  let shift := (frame (.some u)).val
  have matrices : S * diag T.det = T * diag S.det * rev * shift * rev := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diag,u,Matrix.det_fin_two,shift,rev,val_frame,Matrix.mul_apply,Fin.sum_univ_two,column] <;>
      ring
  have scale (z : κ → 𝓞 F) (r : 𝓞 F) : dilate P r z = z ᵥ* P.formAction (diag r) := by
    ext i
    simp [dilate,diag,P.formAction_diagonal,Matrix.vecMul_diagonal]
  obtain ⟨_,l⟩ := dilation left hT P
  obtain ⟨full,r⟩ := dilation right hS P
  have eq : dilate P T.det ∘ (fun o => W o ᵥ* P.formAction S) =
      B ∘ U u ∘ B ∘ dilate P S.det ∘ (fun o => W o ᵥ* P.formAction T) := by
    funext o
    simp only [Function.comp_apply,scale,P.chart_apply,vecMul_vecMul,← map_mul,matrices]
    rfl
  rw [← l a,eq,lower full chain u,r a]

end JetGeometry
