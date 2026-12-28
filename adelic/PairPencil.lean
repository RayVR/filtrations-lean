import PublicPencil

/-!
# Interpolation of two independently prescribed residues

Let V and U be independent, uniform integer representatives.
The pencil (t-T)V + (T-s)U evaluates to (t-s)V and (t-s)U at
s and t. Its coefficient matrix is nonsingular whenever s ≠ t.
This condition does not require that t-s be a unit.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration
open FiltrationCone CatZeroCone Discrete ModP DigitProfile SpectralMeasure
open scoped NNReal RealInnerProductSpace

namespace JetGeometry

variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}
  {s t : 𝓞 F} {θ : DigitProfile}
  {V U : SampleSpace → κ → 𝓞 F}

local notation "E" => (κ ⊕ κ → 𝓞 F)

/-- Full norm passes to the coefficient vector of the interpolant. -/
theorem interpolant_full (ne : s ≠ t)
    (h : A.HasFullNorm (fun _ => θ) (concat V U)) :
    A.HasFullNorm (fun _ => θ) (concat (t • V - s • U) (U - V)) := by
  let L : E →ₗ[𝓞 F] E := {
    toFun v := Sum.elim (t • (v ∘ .inl) - s • (v ∘ .inr)) (v ∘ .inr - v ∘ .inl)
    map_add' u v := by
      ext (k|k) <;> simp [mul_add] <;> ring
    map_smul' r v := by
      ext (k|k) <;> simp <;> ring }
  let R : E →ₗ[𝓞 F] E := {
    toFun v := Sum.elim (v ∘ .inl + s • (v ∘ .inr)) (v ∘ .inl + t • (v ∘ .inr))
    map_add' u v := by
      ext (k|k) <;> simp [mul_add] <;> ring
    map_smul' r v := by
      ext (k|k) <;> simp <;> ring }
  have inverse : R.comp L = (t - s) • LinearMap.id := by
    apply LinearMap.ext
    intro v
    ext (k|k) <;> simp [R,L] <;> ring
  have det : L.det ≠ 0 := by
    have positive : (R.comp L).det ≠ 0 := by
      rw [inverse]
      simp [sub_ne_zero.mpr ne.symm]
    rw [LinearMap.det_comp] at positive
    exact right_ne_zero_of_mul positive
  exact h.linearMap det

/-- With zero weight on the slope, the fibre is the digit point
of the value of the polynomial. -/
theorem value_fibre {a : κ → DigitProfile} {Ω : LimitBundleFiltration A}
    (curve : IsJetCurve a 0 (concat V U) Ω) (r : 𝓞 F) :
    Ω.fibre (r : F) = A.digitPoint a (V + r • U) := by
  have comp : taylorCoordsAt r ∘ concat V U = concat (V + r • U) U := by
    ext o (k|k) <;> simp [taylorCoordsAt,concat]
  have full := curve.full r
  rw [comp] at full
  rw [curve.fibre_eq,comp,full.digitPoint_sumElim,digitPoint_zero,coneAdd_zero]

/-- The two fibres recover the two input digit points, even at
centres that have the same residue at a fixed prime. -/
theorem interpolant_fibres {a : κ → DigitProfile} {Ω : LimitBundleFiltration A}
    (ne : s ≠ t) (finite : DependsOnFinite V) (finite' : DependsOnFinite U)
    (curve : IsJetCurve a 0 (concat (t • V - s • U) (U - V)) Ω) :
    Ω.fibre (s : F) = A.digitPoint a V ∧ Ω.fibre (t : F) = A.digitPoint a U := by
  have first : t • V - s • U + s • (U - V) = (t-s) • V := by
    rw [smul_sub,sub_smul]
    abel
  have second : t • V - s • U + t • (U - V) = (t-s) • U := by
    rw [smul_sub,sub_smul]
    abel
  rw [value_fibre curve,value_fibre curve,first,second,
    digitPoint_smul_right finite (sub_ne_zero.mpr ne.symm),
    digitPoint_smul_right finite' (sub_ne_zero.mpr ne.symm)]
  exact ⟨rfl,rfl⟩

end JetGeometry
