import SameDistances
import FractionalContact
import PublicPencil

/-!
# Fibre distances on the whole projective line

One full pencil with a single digit separates every pair of
points over the number field. Clear their denominators together
and use the same change of scale on both fibres.
-/
noncomputable section
open NumberField IsDedekindDomain ParabolicBundle LimitBundleFiltration
open FiltrationCone CatZeroCone Discrete ModP DigitProfile SpectralMeasure Matrix
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {W : SampleSpace → Unit ⊕ Unit → 𝓞 F} {Ω : LimitBundleFiltration A}

local notation "incl" => algebraMap (𝓞 F) F

private theorem common_scale (s t : OnePoint F) (ne : s ≠ t) :
    ∃ (d : 𝓞 F) (nd : incl d ≠ 0) (u v : OnePoint (𝓞 F)), u ≠ v ∧
      scaleLine _ nd s = u.map incl ∧ scaleLine _ nd t = v.map incl := by
  classical
  let x (z : OnePoint F) : F := Option.getD z 0
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 F)) {s,t} x
  have nd : incl d.val ≠ 0 :=
    RingOfIntegers.coe_ne_zero_iff.mpr (nonZeroDivisors.ne_zero d.2)
  have get (z : OnePoint F) (hz : z ∈ ({s,t} : Finset (OnePoint F))) :
      ∃ u : OnePoint (𝓞 F), scaleLine _ nd z = u.map incl := by
    cases z with
    | infty => exact ⟨.infty,by simp⟩
    | coe y =>
      obtain ⟨b,hb⟩ := h _ hz
      refine ⟨.some b,?_⟩
      change incl b = d.val • y at hb
      rw [Algebra.smul_def] at hb
      rw [scaleLine_finite,← hb]
      rfl
  obtain ⟨u,hu⟩ := get s (by simp)
  obtain ⟨v,hv⟩ := get t (by simp)
  refine ⟨d.val,nd,u,v,?_,hu,hv⟩
  intro eq
  have same := hu.trans ((congrArg (OnePoint.map incl) eq).trans hv.symm)
  apply ne
  unfold scaleLine at same
  rw [RationalMap.mobius_apply,RationalMap.mobius_apply] at same
  exact MulAction.injective _ same

/-- The two parameters can be arbitrary fractions or infinity.
Only the profile of the first coefficient carries weight. -/
theorem projective_orthogonal {κ : Type} [Fintype κ] {θ : DigitProfile} {a : κ → DigitProfile}
    {W : SampleSpace → κ ⊕ κ → 𝓞 F} (full : A.HasFullNorm (fun _ => θ) W)
    (support : ∀ k, (a k).IsSupportedIn θ) (curve : IsJetCurve a 0 W Ω)
    (s t : OnePoint F) (ne : s ≠ t) : ⟪Ω.fibre s,Ω.fibre t⟫ = 0 := by
  classical
  obtain ⟨d,nd,u,v,apart,hu,hv⟩ := common_scale s t ne
  let P := linearPolynomialCoords κ
  let M : Matrix (Fin 2) (Fin 2) (𝓞 F) := !![1,0;0,d]
  let V := fun o => W o ᵥ* P.formAction M
  have dn := RingOfIntegers.coe_ne_zero_iff.mp nd
  have flat : A.HasFullNorm (fun _ => θ) V :=
    form_full P (M := M) (by simp [M,Matrix.det_fin_two,dn]) full
  obtain ⟨Ψ,h⟩ := (pencil flat support curve.interlaced).1.exists
  have under : ∀ k, (Sum.elim a (0 : κ → DigitProfile) k).IsSupportedIn θ :=
    Sum.rec support fun _ => by simp [IsSupportedIn]
  have eq (o i) : V o i = W o i * d ^ P.order (P.rev i) := by
    simp [V,M,P.formAction_diagonal,Matrix.vecMul_diagonal]
  have change := scale_taylor nd eq full under (.linear curve.interlaced)
    curve.toMeetsConditions h.toMeetsConditions curve.norm_eq.le h.norm_eq.le
  rw [← change,fibre_pullback,fibre_pullback,hu,hv]
  exact orthogonal_pencil flat support h apart

variable (𝔭 : HeightOneSpectrum (𝓞 F))
local notation "θ" => window 1 1 (𝔭.p : ℝ)
local notation "a" => (fun _ : Unit => θ)

/-- No integrality hypothesis on the parameters is necessary. -/
theorem projective_distances (full : A.HasFullNorm (fun _ => θ) W)
    (curve : IsJetCurve a 0 W Ω) (s t : OnePoint F) (ne : s ≠ t) :
    dist (Ω.fibre s) (Ω.fibre t)^2 = 2*Real.log 𝔭.p := by
  have period : IsPeriodSum 𝔭.p 1 θ := (first_window 𝔭.prime_p).left ()
  have support : ∀ k, (a k).IsSupportedIn θ := fun _ => period.eq_one
  have eq := integral_distances 𝔭 full curve .infty (.some 0) (by simp)
  rw [dist_sq_eq,orthogonal_pencil full support curve
    (s := .infty) (t := .some 0) (by simp),norm_fibre,norm_fibre] at eq
  rw [dist_sq_eq,norm_fibre,norm_fibre,projective_orthogonal full support curve s t ne]
  exact eq

/-- The fibre map of a single full pencil is injective on the entire line. -/
theorem separates_line (full : A.HasFullNorm (fun _ => θ) W)
    (curve : IsJetCurve a 0 W Ω) : Function.Injective Ω.fibre := by
  intro s t eq
  by_contra ne
  have d := projective_distances 𝔭 full curve s t ne
  have pos := Real.log_pos (show (1:ℝ) < 𝔭.p by exact_mod_cast 𝔭.prime_p.one_lt)
  rw [eq,dist_self] at d
  linarith

end JetGeometry
