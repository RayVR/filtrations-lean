import FlagMetric

/-!
# An apartment of any finite dimension

The model has arbitrarily many sites of each required size.
The choice of a block fixes the indexing once for the whole
space of weighted flags.
-/

noncomputable section
open Discrete Discrete.PartitionProfile Module RankModule MetricLattice
  RealFiltration CatZeroCone MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace

namespace HeightGeometry.Flags

variable {k V K I : Type} [Field k] [AddCommGroup V] [Module k V] [Field K]
  [Fintype I]

theorem choose_block (k I : Type) [Fintype k] [Nonempty k] [Fintype I] :
    ∃ (S : Finset Site) (_ : I ≃ S), Nonempty (∀ i : S, Discrete.Symbol i.val ≃ k) := by
  let q : ℕ+ := ⟨Fintype.card k,Fintype.card_pos⟩
  let f (i : I) : Site := (q,(Fintype.equivFin I i).val)
  let S := Finset.univ.image f
  have inj : Function.Injective f := fun _ _ h => (Fintype.equivFin I).injective
    (Fin.ext (congrArg Prod.snd h))
  have eq : Fintype.card I = Fintype.card S := by
    rw [Fintype.card_coe,Finset.card_image_of_injective _ inj,Finset.card_univ]
  refine ⟨S,Fintype.equivOfCardEq eq,⟨fun i => Fintype.equivOfCardEq ?_⟩⟩
  unfold Discrete.Symbol
  rw [ZMod.card]
  obtain ⟨j,_,e⟩ := Finset.mem_image.mp i.2
  rw [← e]
  rfl

variable {J : Type} (u : I ≃ J)

omit [Fintype I] in
theorem change_index (b : Basis I k V) (x : I → ℝ) :
    levels b x = levels (b.reindex u) (x ∘ u.symm) := by
  funext t
  unfold levels
  congr 1
  ext v
  constructor
  · rintro ⟨i,hi,rfl⟩
    refine ⟨u i,?_,?_⟩
    · simpa using hi
    rw [Basis.reindex_apply,u.symm_apply_apply]
  rintro ⟨i,hi,rfl⟩
  exact ⟨u.symm i,hi,(b.reindex_apply u i).symm⟩

def reindex (F : Flag I k V) : Flag J k V :=
  ⟨F.val,by
    obtain ⟨b,x,h⟩ := F.property
    exact ⟨_,_,h.trans (change_index u b x)⟩⟩

omit [Fintype I] in
theorem reindex_flag (b : Basis I k V) (x : I → ℝ) :
    reindex u (flag b x) = flag (b.reindex u) (x ∘ u.symm) :=
  Subtype.ext (change_index u b x)

omit [Fintype I] in
theorem reindex_injective : Function.Injective (reindex (k := k) (V := V) u) :=
  fun _ _ eq => Subtype.ext (congrArg (fun z : Flag J k V => z.val) eq)

def square (x : I → ℝ) (k : Type) [Fintype k] : ℝ≥0 :=
  ⟨(∑ i, x i ^ 2) * Real.log (Fintype.card k),
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Real.log_natCast_nonneg _)⟩

end HeightGeometry.Flags
