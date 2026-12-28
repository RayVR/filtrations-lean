import AdicProjection
import UnitRow

/-!
# The loss of rank of the row (t,1)

First apply the diagonal matrix (t,1). Its kernel lies
in the kernel of the second projection. The remaining
loss comes from addition on the direct sum.
-/

noncomputable section
open RankModule ValuedModule Matrix MetricLattice
namespace JetGeometry

local notation "J" => (Unit ⊕ Unit)

theorem scaled_row_defect {O : Type} [CommRing O] {N : RankModule O}
    {A D : N.Sub Unit} {U : N.Sub J} (inside : U ≤ A.directSum D) (t : O) :
    dim U - dim (U.map (scaleRow t)) ≤
      dim U - dim (U.map (scaleRow 0)) +
        (dim (A.directSum D) - dim ((A.directSum D).map (scaleRow 1))) := by
  let I := (1 : Matrix Unit Unit O)
  let b : Matrix J J O := ((t • I).fromCols 0).fromRows ((0 : Matrix Unit Unit O).fromCols I)
  have left : scaleRow (1 : O) * b = scaleRow t := by
    simp [b,I,scaleRow,fromCols_mul_fromBlocks]
  have right : scaleRow (0 : O) * b = scaleRow (0 : O) := by
    simp [b,I,scaleRow,fromCols_mul_fromBlocks]
  have good : U.map b ≤ A.directSum D := by
    rintro _ hx
    obtain ⟨x,mem,rfl⟩ := Sub.mem_map.mp hx
    obtain ⟨l,r⟩ := Sub.mem_directSum.mp (inside mem)
    have le := scalar_image_le A t
    have scaled : t • (x ∘ Sum.inl) ∈ A :=
      le (Sub.mem_map.mpr ⟨_,l,by simp⟩)
    apply Sub.mem_directSum.mpr
    unfold b
    rw [onTuples_fromRows,onTuples_fromCols,onTuples_fromCols]
    simpa [I,Function.comp_def] using! And.intro scaled r
  have loss := row_defect (scaleRow 1) good
  have projection := dim_map_add_dim_infKer (scaleRow 0) (U.map b)
  rw [Sub.map_map,left] at loss
  rw [Sub.map_map,right] at projection
  linarith only [loss,projection,CompleteMetricLattice.val_nonneg ((U.map b).infKer (scaleRow 0))]

variable {F : Type} [Field F] {M : RankModule F} {A C D : M.Sub Unit}

theorem lift_second_rank (g : IsCompl A C) :
    dim ((splitLift A D C).map (scaleRow 0)) = dim (splitLift A D C) := by
  have ker : (splitLift A D C).infKer (scaleRow 0) = ⊥ := by
    refine le_bot_iff.mp fun x hx => Sub.mem_bot.mpr ?_
    obtain ⟨hx,zero⟩ := Sub.mem_infKer.mp hx
    obtain ⟨l,_,s⟩ := splitLift_mem.mp hx
    rw [scaleRow_apply,zero_smul,zero_add] at zero
    rw [zero,add_zero] at s
    have left : x ∘ Sum.inl = 0 := Sub.mem_bot.mp
      (g.inf_eq_bot ▸ Sub.mem_inf.mpr ⟨l,s⟩ : x ∘ Sum.inl ∈ (⊥ : M.Sub Unit))
    funext i
    cases i with
    | inl u => exact congrFun left u
    | inr u => exact congrFun zero u
  simpa only [ker,dim_bot,add_zero] using
    dim_map_add_dim_infKer (scaleRow 0) (splitLift A D C)

end JetGeometry
