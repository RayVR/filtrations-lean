import LocalPullback
import FibreMass

/-!
# Complete local data at a split fibre

A sharp pole of positive degree rules out extra multiplicity
once the number of distinct points reaches the degree of the
map. At each of these points all local tests pull back exactly.
-/

noncomputable section
open NumberField ParabolicBundle LimitBundleFiltration CatZeroCone Filter Matrix
open scoped MatrixGroups RealInnerProductSpace

namespace JetGeometry

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
  {Ω : LimitBundleFiltration A} {φ : RationalMap F} {p : OnePoint F}

/-- A coordinate change preserves all local tests after moving
the point. Pull back by the inverse to get the opposite bound. -/
theorem mobius_local (γ : GL (Fin 2) F) (finite : Ω.HasFiniteDegree)
    (s : OnePoint F) (z : A) :
    localParabolicDegree s z (Ω.pullback (RationalMap.mobius γ)) =
      localParabolicDegree (RationalMap.mobius γ s) z Ω := by
  classical
  let g := RationalMap.mobius γ
  let h := RationalMap.mobius γ⁻¹
  have back : ∀ᶠ t in cofinite, g (h t) = t := Eventually.of_forall fun t => by simp [g,h]
  have inv : h (g s) = s := by simp [g,h]
  refine (contact_preimage inv z (Ω.pullback g)).trans_eq ?_ |>.antisymm
    (contact_preimage rfl z Ω)
  rw [pullback_inverse g h back finite]

private theorem at_least_two (x : ℕ∞) (lt : 1 < x) : ((2 : ℕ) : ℕ∞) ≤ x := by
  cases x using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    have le := ENat.natCast_lt_natCast.mp (show ((1 : ℕ) : ℕ∞) < n by simpa using lt)
    exact ENat.natCast_le_natCast.mpr le

/-- A comparison of global degrees proves that the complete
list of poles consists of simple points. -/
theorem simple_fibre (A : FiltrationCone F)
    (esc : Tendsto φ cofinite cofinite) {T : Finset (OnePoint F)}
    (count : φ.degree = T.card) (poles : ∀ t ∈ T, φ t = p) :
    ∀ t ∈ T, φ.multiplicity t p = 1 := by
  classical
  intro t ht
  have simple (i) (hi : i ∈ T) : 1 ≤ φ.multiplicity i p :=
    RationalMap.apply_eq_iff_one_le_multiplicity.mp (poles i hi)
  refine le_antisymm ?_ (simple t ht)
  by_contra! lt
  let ν : T ↪ OnePoint F := Function.Embedding.subtype (· ∈ T)
  let m := fun i : T => if (i : OnePoint F) = t then 2 else 1
  have order (i : T) : (m i : ℕ) ≤ φ.multiplicity (ν i) p := by
    change ((if i.val = t then 2 else 1 : ℕ) : ℕ∞) ≤ φ.multiplicity i.val p
    split
    next eq => rw [eq]; exact at_least_two _ lt
    simpa using simple i i.property
  have bound := fibre_mass A esc ν m order
  have more : (∑ _ : T, (1 : ℕ)) < ∑ i : T, m i := by
    apply Finset.sum_lt_sum
    · intro i _
      unfold m
      split <;> norm_num
    exact ⟨⟨t,ht⟩,Finset.mem_univ _,by simp [m]⟩
  exact (show φ.degree < ∑ i : T, m i by simpa [count] using more).not_ge bound

end JetGeometry
