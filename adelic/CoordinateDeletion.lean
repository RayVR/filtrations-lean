import New.Model.Adelic.Degree.SlopeInequality

/-!
# Presentations that survive deletion of coordinates

The source of a presentation is a subspace. Deletion means
that the specified coordinates of the source must be zero.
The remaining coordinates must still satisfy all the source
equations. The denominator has no effect on this property.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix Filter
  Topology Discrete GaussianModel AdelicModel
open Tensor (mass mass_nonneg)
open scoped House

namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ]
  {A : AdelicModel F} {S : A.M.Sub ι} {l : ι → ℝ}

/-- Every vector in the image has a lift that vanishes
on any prescribed set of at most k source coordinates. -/
def SurvivesDeletion (P : A.Presentation S) (k : ℕ) : Prop :=
  ∀ T : Finset P.A.ι, T.card ≤ k → ∀ y ∈ S,
    ∃ x ∈ P.A.sub, (P.p.mapAlgebraMap F).onTuples x = y ∧ ∀ i ∈ T, x i = 0

theorem no_deletion (P : A.Presentation S) : SurvivesDeletion P 0 := by
  intro T small y hy
  obtain ⟨x,hx,eq⟩ := Sub.mem_map.mp (P.map_eq.symm ▸ hy :
    y ∈ P.A.sub.map (P.p.mapAlgebraMap F))
  exact ⟨x,hx,eq,by simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero small)]⟩

/-- Place two presentations of the same image side by side.
If a deleted coordinate meets the second block, the first
block loses at most k coordinates. Otherwise the second
block alone supplies a lift. -/
theorem add_deletion {P : A.Presentation S} {k : ℕ} (hp : SurvivesDeletion P k)
    (Q : A.Presentation S)
    (d : ℕ+) (image : (P.A.directSum Q.A).sub.map
      ((P.p.fromCols Q.p).mapAlgebraMap F) = S) :
    SurvivesDeletion (A := A) (S := S) ⟨P.A.directSum Q.A,P.p.fromCols Q.p,d,image⟩ (k+1) := by
  intro T small y hy
  change Finset (P.A.ι ⊕ Q.A.ι) at T
  change ∃ x ∈ P.A.sub.directSum Q.A.sub,
    ((P.p.fromCols Q.p).mapAlgebraMap F).onTuples x = y ∧ ∀ i ∈ T, x i = 0
  by_cases few : T.toLeft.card ≤ k
  · obtain ⟨x,hx,out,zero⟩ := hp T.toLeft few y hy
    refine ⟨Sum.elim x 0,by simp [hx],?_,?_⟩
    · simpa [fromCols_map,onTuples_fromCols] using out
    rintro (i|j) hi
    · exact zero i (Finset.mem_toLeft.mpr hi)
    rfl
  have emp : T.toRight = ∅ := by
    have card : T.toLeft.card + T.toRight.card = T.card := Finset.card_toLeft_add_card_toRight
    exact Finset.card_eq_zero.mp (by omega)
  obtain ⟨x,hx,out,_⟩ := no_deletion Q ∅ (by simp) y hy
  refine ⟨Sum.elim 0 x,by simp [hx],?_,?_⟩
  · simpa [fromCols_map,onTuples_fromCols] using out
  rintro (i|j) hi
  · rfl
  exact (Finset.notMem_empty j (emp ▸ Finset.mem_toRight.mpr hi)).elim

/-- The source and kernel have the same image on every
set of at most k coordinates. -/
theorem kernel_coordinates {P : A.Presentation S} {k : ℕ} (hp : SurvivesDeletion P k)
    (T : Finset P.A.ι) (small : T.card ≤ k) (x) (hx : x ∈ P.A.sub) :
    ∃ y ∈ P.kernel.sub, ∀ i ∈ T, y i = x i := by
  have mem : (P.p.mapAlgebraMap F).onTuples x ∈ S := by
    exact P.map_eq.le (Sub.mem_map.mpr ⟨x,hx,rfl⟩)
  obtain ⟨z,hz,out,zero⟩ := hp T small _ mem
  refine ⟨x-z,Sub.mem_infKer.mpr ⟨sub_mem hx hz,?_⟩,fun i hi => ?_⟩
  · rw [map_sub,out,sub_self]
  rw [Pi.sub_apply,zero i hi,sub_zero]

end JetGeometry
