import CommonDirection
import BoxVariation

/-!
# Images in a common frame

Two images of the same matrix have a join given by the
concatenation of their columns. This expresses joint
convexity directly in the lattice of subspaces.
-/

noncomputable section
open ValuedModule Matrix MetricLattice ValuedLattice Set
open HeightGeometry.Joins

namespace HeightGeometry.Columns
variable {O I J R : Type} [CommRing O] [Fintype I] [Fintype J] [Fintype R]
  {M : ValuedModule O}
open Gaussian Discrete Discrete.PartitionProfile

variable (W : ConvexLogVolume O) (g : LocalPerm) {A : Matrix R I O}
  (onto : Function.Surjective A.mulVec)
local notation "V" => ((Site →₀ ℝ) × ℝ)
local notation "U" => (W.lattice ∘ frame g)


include onto in
omit [Fintype R] in
theorem duplicate_onto : Function.Surjective (A.fromCols A).mulVec := by
  intro y
  obtain ⟨x,rfl⟩ := onto y
  exact ⟨Sum.elim x 0,by simp [Matrix.fromCols_mulVec]⟩

omit [Fintype I] [Fintype R] [CommRing O] in
theorem col_double (A : Matrix R I O) :
    col (A.fromCols A) = Sum.elim (col A) (col A) := by
  funext i
  cases i <;> rfl

/-- Image of the product of the column lattices. -/
def imageOf (onto : Function.Surjective A.mulVec) (X : I → V) : W.placeModule.Sub R :=
  atMatrix W.toLogVolume onto (frame g ∘ X)

theorem image_value (X : I → V) :
    val (imageOf W g onto X) = W.vol A (frame g ∘ X) :=
  atMatrix_value W.toLogVolume onto _

theorem image_generates (X : I → V) :
    Generates (col A) (U ∘ X) (imageOf W g onto X) :=
  atMatrix_generates W.toLogVolume onto _

theorem image_constant (x : V) : imageOf W g onto (fun _ => x) = (U x).pow R :=
  (image_generates W g onto _).unique (power (col_span onto) _)

theorem image_double (X Y : I → V) :
    imageOf W g onto X ⊔ imageOf W g onto Y =
      imageOf W g (duplicate_onto onto) (Sum.elim X Y) := by
  have both := (image_generates W g onto X).column_sum (image_generates W g onto Y)
  have dup := image_generates W g (duplicate_onto onto) (Sum.elim X Y)
  rw [col_double,show U ∘ Sum.elim X Y = Sum.elim (U ∘ X) (U ∘ Y) from
    funext fun i => by cases i <;> rfl] at dup
  exact both.unique dup

/-- Joint convexity of the log volume of a pair of images. -/
def PairConvex {E : Type} [AddCommGroup E] [Module ℝ E]
    {L : Type*} [Lattice L] [MetricLattice L] (f : E → L) : Prop :=
  ConvexOn ℝ univ fun p : E × E => val (f p.1 ⊔ f p.2)

theorem image_convex : PairConvex (imageOf W g onto) := by
  unfold PairConvex
  let link : ((I → V) × (I → V)) →ₗ[ℝ] (I ⊕ I → V) :=
    { toFun := fun p => Sum.elim p.1 p.2
      map_add' := fun _ _ => funext fun j => by cases j <;> rfl
      map_smul' := fun _ _ => funext fun j => by cases j <;> rfl }
  simp_rw [image_double,image_value]
  exact (W.convexOn (duplicate_onto onto) (fun _ => g)).comp_linearMap link

theorem image_line (d : V) (t : ℝ) :
    val (imageOf W g onto (t • fun _ => d)) = t*(Fintype.card R*d.2) := by
  change val (imageOf W g onto (fun _ => t • d)) = _
  rw [image_constant]
  have b := W.val_box fun _ : R => frame g (t • d)
  change val ((U (t • d)).pow R) = ∑ _ : R, t*d.2 at b
  rw [b,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

end HeightGeometry.Columns
