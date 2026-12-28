import MatrixFrame

/-!
# Segment formula for a surjective matrix

Append a copy of each column with a common displacement
of its label. The change in log volume equals the row
count times the price of this one segment.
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


theorem gain_const {E : Type} [AddCommGroup E] [Module ℝ E] {L : Type*}
    [Lattice L] [MetricLattice L] {f : E → L}
    (h : PairConvex f) (d : E) (c : ℝ)
    (l : ∀ t : ℝ, val (f (t • d)) = t*c) (x : E) :
    val (f x ⊔ f (x+d)) = val (f x)+val (f 0 ⊔ f d) :=
  common_gain (f := f) (v := d) (c := c) h l x

theorem pair_image (d : V) :
    imageOf W g onto (fun _ => 0) ⊔ imageOf W g onto (fun _ => d) =
      (U 0 ⊔ U d).pow R :=
  ((image_generates W g onto (fun _ => 0)).sup (image_generates W g onto (fun _ => d))).unique
    (power (col_span onto) _)

include g in
theorem power_value (R : Type) [Fintype R] (B : W.placeModule.Sub Unit) :
    val (B.pow R) = Fintype.card R*val B := by
  have zero : val ((U 0).pow R) = 0 := by
    have b := W.val_box fun _ : R => frame g 0
    change val ((U 0).pow R) = ∑ _ : R, (0:ℝ) at b
    rwa [Finset.sum_const_zero] at b
  have u0 : val (U 0) = 0 := W.val_lattice _
  have p := power_change R (U 0) B
  rwa [zero,u0,sub_zero,sub_zero] at p

include onto in
theorem image_segment (X : I → V) (d : V) :
    W.vol (A.fromCols A) (frame g ∘ Sum.elim X (fun i => X i+d)) =
      W.vol A (frame g ∘ X)+Fintype.card R*val (U 0 ⊔ U d) := by
  have eq := gain_const (image_convex W g onto) (fun _ => d)
    (Fintype.card R*d.2) (image_line W g onto d) X
  change val (imageOf W g onto X ⊔ imageOf W g onto (fun i => X i+d)) =
    val (imageOf W g onto X)+
      val (imageOf W g onto (fun _ => 0) ⊔ imageOf W g onto (fun _ => d)) at eq
  rw [image_double,image_value,image_value,pair_image,power_value W g] at eq
  exact eq

end HeightGeometry.Columns
