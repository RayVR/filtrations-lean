import ShearJoint
import SymmetryCriterion

/-!
# Arithmetic height is not intrinsic to the joint divisor data

There is no restriction on the number, supports or growth
rates of the divisor sequences. Every pairing is preserved
on the whole cone when both arguments move. No assertion
of pointwise invariance of an additional reference is made.
-/

noncomputable section
open Discrete Discrete.PartitionProfile NumberField IsDedekindDomain ValuedModule RankModule
  MetricLattice RealFiltration CatZeroCone CatZeroCone.Ultralimit FiltrationCone Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] (X : FiltrationCone F)

theorem change_at_complement {A C D : X.M.Sub Unit}
    (ha : IsDefinableFrom X.steps A) (hc : IsDefinableFrom X.steps C)
    (hd : IsDefinableFrom X.steps D)
    (h : IsCompl A D) (g : IsCompl A C)
    (P : ℕ → X) (σ : ℕ → LocalPerm) (t : ℕ → F) (ht : ∀ k, t k ≠ 0)
    (cong : ∃ a : ℕ → ℕ, ∀ k, t k = 1 + k.factorial * (a k : F)) :
    let ρ := relabelEquiv X σ
    let byC := ρ.trans ((splitEquiv g t ht).trans ρ.symm)
    let byD := ρ.trans ((splitEquiv h t ht).trans ρ.symm)
    let c := regularAction byC (conjugate_regular X g σ t ht)
    let d := regularAction byD (conjugate_regular X h σ t ht)
    PreservesPrimeData X P c → PreservesPrimeData X P d →
    ∃ e : X ≃ X, (PreservesPrimeData X P e ∧
      ∀ (m : ℕ → ℕ) (y w : X),
        (movingDivisor X m).pair (e y) (e w) = (movingDivisor X m).pair y w) ∧
      ∀ (z : X) (b : ℝ), HeightLE z b → splitEquiv g t ht z = z →
        e (ρ.symm z) = ρ.symm (splitEquiv h t ht z) := by
  obtain ⟨a,eq⟩ := cong
  have same : t = fun k => 1 + k.factorial * (a k : F) := funext eq
  subst t
  intro ρ byC byD c d left right
  refine ⟨c.symm.trans d,⟨relative_prime_data left right,?_⟩,?_⟩
  · intro m y w
    have tied : (movingDivisor X m).pair (d (c.symm y)) (d (c.symm w)) =
        (movingDivisor X m).pair (c (c.symm y)) (c (c.symm w)) :=
      shear_joint ha hc hd h g a m σ left right _ _
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at tied
    exact tied
  intro z b cost anchor
  have reg := height_fixed ((relabel_inverse_height X σ z b).mpr cost)
  have atC : c (ρ.symm z) = ρ.symm z := by
    unfold c
    rw [regular_value _ _ reg]
    change ρ.symm (splitEquiv g _ ht (ρ (ρ.symm z))) = _
    rw [Equiv.apply_symm_apply,anchor]
  rw [Equiv.trans_apply,c.symm_apply_eq.mpr atC.symm]
  unfold d
  rw [regular_value _ _ reg]
  change ρ.symm (splitEquiv h _ ht (ρ (ρ.symm z))) = _
  rw [Equiv.apply_symm_apply]


theorem all_divisors_orbit (P : ℕ → X) :
    let keeps (e : X ≃ X) := PreservesPrimeData X P e ∧
      ∀ (m : ℕ → ℕ) (y z : X),
        (movingDivisor X m).pair (e y) (e z) = (movingDivisor X m).pair y z
    ∃ x : X, HeightLE x 0 ∧
      (∀ a : ℝ, 0 ≤ a → ∃ e : X ≃ X, keeps e ∧ ∀ b, HeightLE (e x) b ↔ a ≤ b) ∧
      ∃ e : X ≃ X, keeps e ∧ e x ∉ closure {u : X | ∃ b, HeightLE u b} := by
  intro keeps
  obtain ⟨A,C,D,ha,hc,hd,g,ne,h,fix,base⟩ := independent_split X
  obtain ⟨σ,original,list⟩ := copy_weights X 1 P
  let ρ := relabelEquiv X σ
  let z : X := ofConst (hyperfilter ℕ) (indicator C)
  let x := ρ.symm z
  have zero : HeightLE x 0 := (relabel_inverse_height X σ z 0).mpr (indicator_zero_height hc)
  have realize (t : ℕ → F) (ht : ∀ k, t k ≠ 0)
      (cong : ∃ a : ℕ → ℕ, ∀ k, t k = 1 + k.factorial * (a k : F)) :
      ∃ e : X ≃ X, keeps e ∧ e x = (ρ.trans ((splitEquiv h t ht).trans ρ.symm)) x := by
    obtain ⟨e,keep,apply⟩ := change_at_complement X ha hc hd h g P σ t ht cong
      (prime_weights X g σ t ht ha hc cong P base original list)
      (prime_weights X h σ t ht ha hd cong P fix original list)
    have anchor : splitEquiv g t ht z = z := by
      refine (splitEquiv_indicator g t ht C).unique (Represents.const _) fun k => ?_
      rw [splitScale_anchor]
    refine ⟨e,keep,?_⟩
    change e (ρ.symm z) = ρ.symm (splitEquiv h t ht (ρ (ρ.symm z)))
    rw [Equiv.apply_symm_apply]
    exact apply z 0 (indicator_zero_height hc) anchor
  refine ⟨x,zero,?_,?_⟩
  · intro a pos
    obtain ⟨t,ht,cong,cost⟩ := every_split_height ha hc hd h g ne pos
    obtain ⟨e,keep,eq⟩ := realize t ht cong
    refine ⟨e,keep,fun b => ?_⟩
    rw [eq]
    exact (conjugate_height X h σ t ht z b).trans (cost b)
  obtain ⟨t,ht,cong,outside⟩ := unbounded_split_height ha hc hd h g ne
  obtain ⟨e,keep,eq⟩ := realize t ht cong
  refine ⟨e,keep,?_⟩
  rw [eq]
  exact conjugate_outside X h σ t ht z outside

end JetGeometry
