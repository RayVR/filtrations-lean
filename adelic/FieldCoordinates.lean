import ThreeMarks

/-!
# A projective line with its relation on quadruples

An injection of projective lines can transport the action of
each projectivity. If the images of three points prescribe the
target action, normalization gives a field embedding. This is
the elementary affine argument in projective geometry.
-/

noncomputable section
open NumberField ParabolicBundle FiltrationCone OnePoint
open scoped Matrix

namespace JetGeometry

variable {F E : Type} [Field F] [Field E] [DecidableEq F] [DecidableEq E]
local notation "T" => Option (Fin 2)
local notation "Q" => (T ⊕ Unit)

private theorem affine_coordinates (a b : F) (ne : a ≠ b) :
    ∃ g : GL (Fin 2) F, g • (∞ : OnePoint F) = ∞ ∧
      ∀ x : F, g • (x : OnePoint F) = (((b-a)*x+a : F) : OnePoint F) := by
  refine ⟨.mkOfDetNeZero !![b-a,a;0,1]
    (by simp [Matrix.det_fin_two,sub_ne_zero.mpr ne.symm]),?_,?_⟩
  · simp [smul_infty_eq_ite]
  intro x
  simp [smul_some_eq_ite]

omit [DecidableEq F] [DecidableEq E] in
private theorem field_coordinates [CharZero F] [CharZero E]
    (f : F → E) (zero : f 0 = 0) (one : f 1 = 1)
    (aff : ∀ a b x, f ((b-a)*x+a) = (f b - f a) * f x + f a) :
    ∃ φ : F →+* E, ∀ x, φ x = f x := by
  have mul (a x : F) : f (a*x) = f a * f x := by simpa [zero] using aff 0 a x
  have half : f (1/2) = 1/2 := by
    have eq := aff 1 0 (1/2)
    rw [show ((0: F)-1)*(1/2)+1 = 1/2 by ring,zero,one] at eq
    linear_combination eq/2
  have add (a b : F) : f (a+b) = f a + f b := by
    have eq := aff a b (1/2)
    rw [show (b-a)*(1/2)+a = (a+b)*(1/2) by ring,mul,half] at eq
    linear_combination 2*eq
  exact ⟨⟨⟨⟨f,one⟩,mul⟩,zero,add⟩,fun _ => rfl⟩

/-- The implication on projectivities needs only three fixed
source points. Surjectivity on points is unnecessary. -/
theorem field_of_frames [CharZero F] [CharZero E]
    (σ : OnePoint F ↪ OnePoint E)
    (transport : ∀ (g : GL (Fin 2) F) (k : GL (Fin 2) E),
      k • σ ∞ = σ (g • ∞) →
      k • σ ((0 : F) : OnePoint F) = σ (g • ((0 : F) : OnePoint F)) →
      k • σ ((1 : F) : OnePoint F) = σ (g • ((1 : F) : OnePoint F)) →
      ∀ s, k • σ s = σ (g • s)) :
    ∃ (γ : GL (Fin 2) E) (φ : F →+* E), ∀ s, γ • σ s = OnePoint.map φ s := by
  obtain ⟨p,pn,pz,po⟩ := standard_frame F
  obtain ⟨γ,hn,hz,ho⟩ := frame_to_standard (p.trans σ)
  simp only [Function.Embedding.trans_apply,pn,pz,po] at hn hz ho
  have finite (x : F) : ∃ y : E, γ • σ (x : OnePoint F) = (y : OnePoint E) := by
    cases eq : γ • σ (x : OnePoint F) with
    | coe y => exact ⟨y,rfl⟩
    | infty => exact (coe_ne_infty _ (σ.injective (MulAction.injective γ (eq.trans hn.symm)))).elim
  choose f value using finite
  have zero : f 0 = 0 := coe_injective ((value 0).symm.trans hz)
  have one : f 1 = 1 := coe_injective ((value 1).symm.trans ho)
  have inj : Function.Injective f := by
    intro a b he
    exact coe_injective (σ.injective (MulAction.injective γ (by simp only [value,he])))
  have aff (a b x : F) : f ((b-a)*x+a) = (f b - f a) * f x + f a := by
    by_cases ne : a = b
    · simp [ne]
    obtain ⟨g,gn,gv⟩ := affine_coordinates a b ne
    obtain ⟨h,hn',hv⟩ := affine_coordinates (f a) (f b) (inj.ne ne)
    let k := γ⁻¹ * (h * γ)
    have rel (s : OnePoint F) :
        k • σ s = σ (g • s) ↔ h • γ • σ s = γ • σ (g • s) := by
      rw [show k = γ⁻¹ * (h * γ) from rfl,mul_smul,inv_smul_eq_iff,mul_smul]
    have eq := transport g k
      ((rel ∞).mpr (by rw [gn,hn,hn']))
      ((rel _).mpr (by rw [gv,value,value,hv,zero]; simp))
      ((rel _).mpr (by rw [gv,value,value,hv,one]; simp))
    have hx := (rel _).mp (eq (x : OnePoint F))
    rw [gv,value,value,hv] at hx
    exact coe_injective hx.symm
  obtain ⟨φ,eq⟩ := field_coordinates f zero one aff
  refine ⟨γ,φ,fun s => ?_⟩
  cases s with
  | infty => exact hn
  | coe x => rw [value,map_some,eq]

end JetGeometry
