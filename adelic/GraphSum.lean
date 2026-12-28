import ResidueLattice

/-!
# Finite quotients associated to integral operators

The sum of two graphs, with arbitrary subgroups allowed
as vertical errors, is the inverse image of the range of
the difference enlarged by both error subgroups.
-/

noncomputable section
open Function Module
namespace HeightGeometry.Graphs
open Observations
variable {Λ : Type} [AddCommGroup Λ]
  {ι : Type} [Fintype ι] (b : Basis ι ℤ Λ)
  (A B : Λ →ₗ[ℤ] Λ)

/-- The error of a graph equation. -/
def error : Λ × Λ →+ Λ where
  toFun z := z.2 - A z.1
  map_zero' := by simp
  map_add' := by intros; simp; abel

theorem onto : Surjective (error A) :=
  fun y => ⟨(0,y),show y - A 0 = y by simp⟩

def graph (L : AddSubgroup Λ) : AddSubgroup (Λ × Λ) := L.comap (error A)

theorem graph_index (L : AddSubgroup Λ) : (graph A L).index = L.index :=
  L.index_comap_of_surjective (onto A)

theorem graph_sum (L M : AddSubgroup Λ) :
    graph A L ⊔ graph B M =
      graph A ((B-A).range.toAddSubgroup ⊔ (L ⊔ M)) := by
  ext z
  rw [AddSubgroup.mem_sup]
  change _ ↔ z.2 - A z.1 ∈ (B-A).range.toAddSubgroup ⊔ (L ⊔ M)
  constructor
  · rintro ⟨⟨x,y⟩,l,⟨s,t⟩,m,rfl⟩
    refine AddSubgroup.mem_sup.mpr ⟨(B-A) s,⟨s,rfl⟩,(y-A x)+(t-B s),
      AddSubgroup.mem_sup.mpr ⟨_,l,_,m,rfl⟩,?_⟩
    simp only [Prod.snd_add,Prod.fst_add,LinearMap.sub_apply,map_add]
    abel
  intro h
  obtain ⟨v,⟨s,rfl⟩,w,e,h⟩ := AddSubgroup.mem_sup.mp h
  obtain ⟨l,hl,m,hm,rfl⟩ := AddSubgroup.mem_sup.mp e
  refine ⟨(z.1-s,A (z.1-s)+l),?_,(s,B s+m),?_,?_⟩
  · change A _ + l - A _ ∈ L
    rwa [add_sub_cancel_left]
  · change B s + m - B s ∈ M
    rwa [add_sub_cancel_left]
  ext
  · simp
  simp only [Prod.snd_add,map_sub]
  rw [LinearMap.sub_apply] at h
  calc
    _ = (B s - A s + (l + m)) + A z.1 := by abel
    _ = z.2 := by rw [h,sub_add_cancel]

def atLevel (n : ℕ) : AddSubgroup (Λ × Λ) := graph A (multiples Λ n)

include b in
theorem level_index (n : ℕ) (hn : 0 < n) : (atLevel A n).index = n ^ Fintype.card ι :=
  (graph_index A _).trans (multiples_index b n hn)

include b in
theorem level_finite (n : ℕ) (hn : 0 < n) : (atLevel A n).FiniteIndex :=
  ⟨by rw [level_index b A n hn]; exact pow_ne_zero _ hn.ne'⟩

theorem level_sum (n : ℕ) :
    (atLevel A n ⊔ atLevel B n).index =
      ((B-A).range.toAddSubgroup ⊔ multiples Λ n).index := by
  rw [atLevel,atLevel,graph_sum,sup_idem,graph_index]

end HeightGeometry.Graphs
