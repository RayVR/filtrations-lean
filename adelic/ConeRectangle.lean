import Lib.CatZero.Flat

/-!
# Equality for four points of a CAT(0) cone

Suppose the inner product of two sums equals the sum
of the four pairings. Then the four points can change
partners. Both the total and the new pairing agree with
their Euclidean formulas.
-/

noncomputable section
open CatZeroCone
open scoped CatZeroCone NNReal RealInnerProductSpace
namespace HeightGeometry.Frame

variable {X : Type*} [CatZeroCone X] {a b c d : X}

theorem rectangle_parts
    (e : ⟪a ∔ b,c ∔ d⟫ = ⟪a,c⟫ + ⟪a,d⟫ + (⟪b,c⟫ + ⟪b,d⟫)) :
    Splits a b c ∧ Splits a b d ∧ Splits c d (a ∔ b) := by
  have u := inner_add_inner_le c a b
  have v := inner_add_inner_le d a b
  have w := inner_add_inner_le (a ∔ b) c d
  rw [CatZeroCone.inner_comm _ c,CatZeroCone.inner_comm _ d] at w
  rw [CatZeroCone.inner_comm a c,CatZeroCone.inner_comm a d,
    CatZeroCone.inner_comm b c,CatZeroCone.inner_comm b d] at e
  unfold Splits
  rw [CatZeroCone.inner_comm (a ∔ b) c,CatZeroCone.inner_comm (a ∔ b) d]
  exact ⟨by linarith only [u,v,w,e],by linarith only [u,v,w,e],by linarith only [u,v,w,e]⟩

theorem rectangle_pair
    (e : ⟪a ∔ b,c ∔ d⟫ = ⟪a,c⟫ + ⟪a,d⟫ + (⟪b,c⟫ + ⟪b,d⟫)) :
    (a ∔ b) ∔ (c ∔ d) = (a ∔ c) ∔ (b ∔ d) ∧
    ⟪a ∔ c,b ∔ d⟫ = ⟪a,b⟫ + ⟪a,d⟫ + (⟪c,b⟫ + ⟪c,d⟫) := by
  obtain ⟨u,v,w⟩ := rectangle_parts e
  have p : Splits c d a := (rectangle_parts (a := c) (b := d) (c := a) (d := b)
    (by rw [CatZeroCone.inner_comm,e,CatZeroCone.inner_comm c a,CatZeroCone.inner_comm c b,
      CatZeroCone.inner_comm d a,CatZeroCone.inner_comm d b]; ring)).1
  have swap : (a ∔ c) ∔ b = (a ∔ b) ∔ c := by
    rw [u.rotate.symm.rotate.rotate.coneAdd_assoc,coneAdd_comm c b,u.coneAdd_assoc]
  have t : Splits (a ∔ c) b d := by
    unfold Splits
    rw [swap,w.rotate.rotate,v,p.rotate.rotate]
    ring
  constructor
  · rw [← t.coneAdd_assoc,swap,w.rotate.rotate.coneAdd_assoc]
  rw [t.rotate,CatZeroCone.inner_comm (a ∔ c) b,CatZeroCone.inner_comm (a ∔ c) d,
    u.rotate.rotate.symm,p.rotate.rotate,CatZeroCone.inner_comm b a,CatZeroCone.inner_comm b c,
    CatZeroCone.inner_comm d a,CatZeroCone.inner_comm d c]
  ring

end HeightGeometry.Frame
