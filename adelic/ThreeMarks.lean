import AdelicContact

/-!
# Projective change of an ordered triple

Every triple is equivalent to infinity, zero and one.
The squared norm of a marked filtration is invariant under
a simultaneous change of the marked points.
-/

noncomputable section
open NumberField IsDedekindDomain ParabolicBundle LimitBundleFiltration FiltrationCone
open CatZeroCone Discrete ModP Filter Topology
open scoped NNReal RealInnerProductSpace Matrix nonZeroDivisors

namespace JetGeometry
variable {F I J : Type} [Field F] [NumberField F] [Fintype I] [Fintype J]
  {A : FiltrationCone F}

open OnePoint

variable {K : Type} [Field K] [DecidableEq K]
local notation "T" => Option (Fin 2)

theorem standard_frame (K : Type) [Field K] :
    ∃ p : T ↪ OnePoint K, p none = ∞ ∧
      p (Option.some 0) = ((0 : K) : OnePoint K) ∧ p (Option.some 1) = ((1 : K) : OnePoint K) := by
  let u : Fin 2 ↪ OnePoint K := ⟨fun i => ↑(![0,1] i : K),by
    intro i j h
    have eq := OnePoint.coe_injective h
    fin_cases i <;> fin_cases j <;> simp_all⟩
  exact ⟨u.optionElim ∞ (by rintro ⟨i,hi⟩; exact coe_ne_infty _ hi),rfl,rfl,rfl⟩

theorem frame_to_standard (ν : T ↪ OnePoint K) :
    ∃ g : GL (Fin 2) K, g • ν none = ∞ ∧
      g • ν (Option.some 0) = ((0 : K) : OnePoint K) ∧
      g • ν (Option.some 1) = ((1 : K) : OnePoint K) := by
  obtain ⟨h,atInf⟩ : ∃ h : GL (Fin 2) K, h • ν none = ∞ := by
    cases ν none with
    | infty => exact ⟨1,one_smul ..⟩
    | coe a =>
      refine ⟨.mkOfDetNeZero !![0,1;1,-a] (by simp [Matrix.det_fin_two]),?_⟩
      simp [smul_some_eq_ite]
  have finite (i : Fin 2) : ∃ x : K, h • ν (Option.some i) = (x : OnePoint K) := by
    cases eq : h • ν (Option.some i) with
    | coe x => exact ⟨x,rfl⟩
    | infty => exact (Option.some_ne_none i
        (ν.injective (MulAction.injective h (eq.trans atInf.symm)))).elim
  obtain ⟨x,hx⟩ := finite 0
  obtain ⟨y,hy⟩ := finite 1
  have ne : y ≠ x := by
    rintro rfl
    exact one_ne_zero (Option.some.inj (ν.injective (MulAction.injective h (hy.trans hx.symm))))
  have nz := sub_ne_zero.mpr ne
  let b : GL (Fin 2) K := .mkOfDetNeZero !![1,-x;0,y-x] (by simp [Matrix.det_fin_two,nz])
  refine ⟨b*h,?_,?_,?_⟩
  · rw [mul_smul,atInf]
    simp [b,smul_infty_eq_ite]
  · rw [mul_smul,hx]
    simp [b,smul_some_eq_ite,nz]
  rw [mul_smul,hy]
  simp [b,smul_some_eq_ite,nz,← sub_eq_add_neg]

theorem match_three (ν μ : T ↪ OnePoint K) :
    ∃ g : GL (Fin 2) K, ∀ i, g • ν i = μ i := by
  obtain ⟨a,ax,ay,az⟩ := frame_to_standard ν
  obtain ⟨b,bx,by',bz⟩ := frame_to_standard μ
  refine ⟨b⁻¹*a,fun i => ?_⟩
  rw [mul_smul,inv_smul_eq_iff]
  cases i with
  | none => exact ax.trans bx.symm
  | some i =>
    fin_cases i
    · exact ay.trans by'.symm
    exact az.trans bz.symm

theorem hn_norm_projective [DecidableEq F] (ν μ : I ↪ OnePoint F) (z : I → A)
    (g : GL (Fin 2) F) (same : ∀ i, g • ν i = μ i) :
    ‖hnFiltration ν z‖ = ‖hnFiltration μ z‖ := by
  rw [← norm_fibre (hnFiltration ν z) ∞,fibre_hnFiltration_mobius μ z _ g same,norm_fibre]

theorem triple_invariant (ν μ : T ↪ OnePoint F) (z : T → A) :
    ‖hnFiltration ν z‖ = ‖hnFiltration μ z‖ := by
  classical
  obtain ⟨g,eq⟩ := match_three ν μ
  exact hn_norm_projective ν μ z g eq

end JetGeometry
