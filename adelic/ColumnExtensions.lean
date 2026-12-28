import MatrixSegment
import DoubleColumns

/-!
# A common finite sum of segments on every column

Adjoin a translated copy of each column. The same operation
applies to the doubled list, so induction allows any finite
sum of segment supports.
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


open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {r : Ω → ((Site →₀ ℝ) × ℝ) →ₗ[ℝ] ℝ}
  (ir : ∀ x, Integrable (fun ω => r ω x) P) (values : Values (W.lattice ∘ frame g) r P)

/-- The sum of the positive parts of a list of evaluations. -/
def extra {J : Type} (r : Ω → V →ₗ[ℝ] ℝ) (s : Finset J) (D : J → V) (ω : Ω) : ℝ :=
  ∑ j ∈ s, max 0 (r ω (D j))

omit [MeasurableSpace Ω] in
theorem extra_poly {H : Type} (s : Finset H) (D : H → V) : Polyhedral r (extra r s D) :=
  Polyhedral.sum s fun j _ => Polyhedral.zero.max (Polyhedral.single (D j))

include values in
theorem gain_integral (d : V) :
    val (U 0 ⊔ U d) = ∫ ω, max 0 (r ω d) ∂P := by
  have pair := ((Represents.single (r := r) (u := U) 0).max
    (Represents.single d)).value values
  simpa only [map_zero] using pair

/-- The common change to the support of each column
is charged exactly once for each row. -/
def ExtendsBy (W : ConvexLogVolume O) (g : LocalPerm) (r : Ω → V →ₗ[ℝ] ℝ) (P : Measure Ω)
    (R : Type) [Fintype R] (f : Ω → ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (A : Matrix R I O), A.mulVec.Surjective → ∀ X : I → V,
    ∃ (Y : I → W.placeModule.Sub Unit) (B : W.placeModule.Sub R),
      Generates (col A) Y B ∧
      (∀ i, Represents (W.lattice ∘ frame g) r (fun ω => f ω+r ω (X i)) (Y i)) ∧
      val B = W.vol A (frame g ∘ X)+Fintype.card R*(∫ ω, f ω ∂P)

theorem zero_extra : ExtendsBy W g r P R (fun _ => 0) := by
  intro K fk M h X
  refine ⟨_,_,image_generates W g h X,fun i => ?_,?_⟩
  · simp only [zero_add]
    exact Represents.single _
  rw [image_value,integral_zero,mul_zero,add_zero]

include ir values

theorem add_extra {f : Ω → ℝ} (int : Integrable f P) (h : ExtendsBy W g r P R f) (d : V) :
    ExtendsBy W g r P R (fun ω => max 0 (r ω d)+f ω) := by
  intro K fk M sur X
  obtain ⟨Y,B,gen,reps,cost⟩ := h _ _ (duplicate_onto sur)
    (Sum.elim X fun i => X i+d)
  refine ⟨_,B,gen.fold,fun i => ?_,?_⟩
  · have m := (reps (.inl i)).max (reps (.inr i))
    have e : (fun ω => max 0 (r ω d)+f ω+r ω (X i)) =
        (fun ω => max (f ω+r ω (X i)) (f ω+r ω (X i+d))) := by
      funext ω
      rw [map_add]
      simp only [max_def]
      split_ifs <;> linarith
    rw [e]
    exact m
  rw [cost,image_segment W g sur,gain_integral W g values]
  have j : Integrable (fun ω => max 0 (r ω d)) P := (integrable_zero Ω ℝ P).sup (ir d)
  rw [integral_add j int]
  ring

theorem all_extra {H : Type} (s : Finset H) (D : H → V) :
    ExtendsBy W g r P R (extra r s D) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show extra r (∅ : Finset H) D = (fun _ => 0) by funext ω; simp [extra]]
    exact zero_extra W g
  | @insert i s hi ih =>
    have e := add_extra W g ir values ((extra_poly s D).integrable ir) ih (D i)
    rw [show extra r (insert i s) D = (fun ω => max 0 (r ω (D i))+extra r s D ω) from
      funext fun ω => Finset.sum_insert hi]
    exact e

end HeightGeometry.Columns
