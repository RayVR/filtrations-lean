import EliminateRows

/-!
# A cut with auxiliary coordinates

The outputs are (z + h w, x + y, c x + D w).
The first two extra inputs and the last one give a right inverse.
When w is free, elimination replaces the first output by z − h E c x.
-/

noncomputable section
open ValuedModule RankModule Matrix MetricLattice
namespace HeightGeometry.Tower

variable {O I J K : Type} [CommRing O] {M : RankModule O}
  [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
  [DecidableEq I] [DecidableEq J]
  (h : Matrix I K O) (c : Matrix K J O) (D E : Matrix K K O)
local notation "a₀" => (cutMatrix (0 : Matrix I J O))
local notation "h₀" => (Matrix.fromRows h (0 : Matrix J K O))
local notation "c₀" => (Matrix.fromCols (Matrix.fromCols c (0 : Matrix K J O)) (0 : Matrix K I O))

def sparseCut : Matrix ((I ⊕ J) ⊕ K) (((J ⊕ J) ⊕ I) ⊕ K) O :=
  (Matrix.fromCols a₀ h₀).fromRows (Matrix.fromCols c₀ D)

theorem sparseCut_onto (de : D * E = 1) : Function.Surjective (sparseCut h c D).mulVec := by
  intro x
  let w := E *ᵥ (x ∘ Sum.inr)
  let z := (x ∘ Sum.inl ∘ Sum.inl) - h *ᵥ w
  let y := x ∘ Sum.inl ∘ Sum.inr
  refine ⟨Sum.elim (Sum.elim (Sum.elim (0 : J → O) y) z) w,?_⟩
  have dw : D *ᵥ w = x ∘ Sum.inr := by unfold w; rw [Matrix.mulVec_mulVec,de,one_mulVec]
  rw [sparseCut,fromRows_mulVec,fromCols_mulVec,fromCols_mulVec]
  change (a₀ *ᵥ Sum.elim (Sum.elim (0 : J → O) y) z + h₀ *ᵥ w) ⊕ᵥ
      (c₀ *ᵥ Sum.elim (Sum.elim (0 : J → O) y) z + D *ᵥ w) = x
  simp only [cutMatrix,fromRows_mulVec,fromCols_mulVec,Function.comp_def,
    Sum.elim_inl,Sum.elim_inr,zero_mulVec,one_mulVec,zero_add,add_zero,dw,
    show (fun i : J => (0 : J → O) i) = 0 from rfl,mulVec_zero]
  ext i
  rcases i with (i|i)|i
  · exact sub_add_cancel _ _
  · exact add_zero _
  · rfl

omit [Fintype I] [Fintype J] [Fintype K] [DecidableEq K] in
theorem sparseCut_base {R : Type} [CommRing R] [Algebra O R] :
    (sparseCut h c D).mapAlgebraMap R =
      sparseCut (h.mapAlgebraMap R) (c.mapAlgebraMap R) (D.mapAlgebraMap R) := by
  unfold sparseCut cutMatrix Matrix.mapAlgebraMap
  simp only [fromRows_map,fromCols_map]
  simp

theorem sparseCut_top (de : D * E = 1) (ed : E * D = 1)
    (U S : M.Sub J) (T : M.Sub I) :
    dim ((((U.directSum S).directSum T).directSum (⊤ : M.Sub K)).map (sparseCut h c D)) =
      Fintype.card K + dim (((U.directSum S).directSum T).map (cutMatrix (-(h * E * c)))) := by
  rw [sparseCut,eliminate_rows _ _ _ _ D E de ed]
  have e : a₀ - h₀ * E * c₀ = cutMatrix (-(h * E * c)) := by
    rw [fromRows_mul,fromRows_mul,Matrix.zero_mul,Matrix.zero_mul,Matrix.mul_fromCols,
      Matrix.mul_fromCols,Matrix.mul_zero,Matrix.mul_zero]
    ext i j
    rcases i with i|i <;> rcases j with (j|j)|j <;> simp [cutMatrix]
  rw [e]

end HeightGeometry.Tower
