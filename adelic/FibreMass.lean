import PoleDegree
import LimitTransport

/-!
# A bound on the total multiplicity from one local test

Move a sharp test of degree one to any point on the projective
line. The pullback has degree at most the degree of the map.
Each preimage contributes at least its multiplicity to this
bound. The argument works for partial lists of preimages.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration CatZeroCone Filter Matrix OnePoint
open scoped MatrixGroups RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {φ : RationalMap F} {p : OnePoint F}

omit [NumberField F] in
theorem pole_frame [DecidableEq F] (p : OnePoint F) :
    ∃ γ : GL (Fin 2) F, γ • p = ∞ := by
  cases p with
  | infty => exact ⟨1,one_smul ..⟩
  | coe x =>
    refine ⟨.mkOfDetNeZero !![0,1;1,-x] (by simp [Matrix.det_fin_two]),?_⟩
    simp [smul_some_eq_ite]

omit [NumberField F] in
theorem mobius_escapes (γ : GL (Fin 2) F) :
    Tendsto (RationalMap.mobius γ) cofinite cofinite := by
  classical
  exact Function.Injective.tendsto_cofinite fun _ _ h =>
    MulAction.injective γ (by simpa only [RationalMap.mobius_apply] using h)

/-- A local test attains the whole unit degree at any prescribed point. -/
theorem sharp_unit (A : FiltrationCone F) (p : OnePoint F) :
    ∃ Ω ∈ hnClosure A, Ω.HasFiniteDegree ∧ Ω.degree = 1 ∧
      ∃ u : A, Ω.degree + ⟪Ω,const u⟫ ≤ localParabolicDegree p u Ω := by
  classical
  obtain ⟨Ω,member,finite,degree,_,_,u,test⟩ := orthogonal_curve A one_pos
  obtain ⟨γ,hγ⟩ := pole_frame p
  let g := RationalMap.mobius γ
  have esc : Tendsto g cofinite cofinite := mobius_escapes γ
  have pole : g p = ∞ := by simpa [g] using hγ
  have eq : (Ω.pullback g).degree = 1 := (mobius_degree γ finite).trans degree
  refine ⟨Ω.pullback g,hn_pullback_mem esc member,finite.pullback _,eq,u,?_⟩
  rw [eq,pullback_constant_pairing member esc]
  exact test.trans (contact_preimage pole _ _)

/-- The sum of the orders in a rational fibre cannot exceed
the degree. The sharp filtration supplies the bound. -/
theorem fibre_mass (A : FiltrationCone F) (esc : Tendsto φ cofinite cofinite)
    {I : Type} [Fintype I] (ν : I ↪ OnePoint F) (m : I → ℕ)
    (order : ∀ i, m i ≤ φ.multiplicity (ν i) p) : ∑ i, m i ≤ φ.degree := by
  obtain ⟨Ω,member,finite,one,u,test⟩ := sharp_unit A p
  have le := (pole_degree_lower member finite test esc ν m order).trans
    (finite.degreeLE.pullback φ).degree_le
  rw [one,mul_one,mul_one,← Nat.cast_sum] at le
  exact_mod_cast le

/-- At every point the exact order is a positive integer no
larger than the degree. -/
theorem finite_order (A : FiltrationCone F) (esc : Tendsto φ cofinite cofinite)
    (s : OnePoint F) :
    ∃ m : ℕ, 0 < m ∧ m ≤ φ.degree ∧ φ.multiplicity s (φ s) = m := by
  have le (m : ℕ) (h : (m : ℕ∞) ≤ φ.multiplicity s (φ s)) : m ≤ φ.degree := by
    let ν : Unit ↪ OnePoint F := ⟨fun _ => s,Function.injective_of_subsingleton _⟩
    simpa using fibre_mass A esc ν (fun _ => m) (p := φ s) (fun _ => h)
  have lower : 1 ≤ φ.multiplicity s (φ s) :=
    RationalMap.apply_eq_iff_one_le_multiplicity.mp rfl
  cases eq : φ.multiplicity s (φ s) using ENat.recTopCoe with
  | top =>
    have bad := le (φ.degree+1) (by rw [eq]; exact le_top)
    omega
  | coe m =>
    rw [eq,← Nat.cast_one,ENat.natCast_le_natCast] at lower
    exact ⟨m,lower,le m eq.ge,rfl⟩

end JetGeometry
