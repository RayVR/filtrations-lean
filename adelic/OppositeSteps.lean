import MixedCoarea

/-!
# The two sides of a cut span the target

Reflection takes place in the frame of each column.
The two image spaces cover the output even at ties.
-/

noncomputable section
open ValuedModule Matrix MetricLattice ValuedLattice Set Gaussian Gaussian.ConvexLogVolume
  Discrete Discrete.PartitionProfile PlaceModule RankModule Filter Topology MeasureTheory
open scoped NNReal

namespace HeightGeometry.Windows
variable {O I R : Type} [CommRing O] [Fintype I] [Fintype R]
  {P : PlaceModule O} (A : Matrix R I O)
variable (J : GaussianLogVolume O) (p : I → Label)
local notation "B" => J.placeModule.ball
local notation "D" => domain J.toConvexLogVolume p

open HeightGeometry.Columns
local notation "V" => ((Site →₀ ℝ) × ℝ)

theorem cover_step (g : LocalPerm) (a : V) (t : ℝ) :
    J.step ((-t) +ᵥ frame g a) ⊔ J.step ((- -t) +ᵥ frame g (-a)) = ⊤ := by
  have whole : ⊤ ≤ J.step 0 := ray_le_iff.2 <| ge_of_tendsto' (J.tendsto_layers 0)
    fun c n => by simpa using! (J.layers_zero n).ge
  let b : V := (a.1,a.2 + -t)
  have pos : (-t) +ᵥ frame g a = frame g b := rfl
  have neg : (- -t) +ᵥ frame g (-a) = frame g (-b) := by
    apply Prod.ext
    · rfl
    change -a.2 + - -t = -(a.2 + -t)
    ring
  rw [pos,neg,eq_top_iff]
  exact whole.trans (by simpa using (J.step_add_mem_uIcc g b (-b)).2)

theorem generates_map {M : RankModule O} (u : I → M.Sub Unit) :
    Generates (col A) u ((Sub.box u).map A) := by
  intro C
  rw [Sub.map_le_iff_mem_hom,Sub.mem_box_hom]
  rfl

def imageAt (J : GaussianLogVolume O) (A : Matrix R I O) (p : I → Label) (t : ℝ) :=
  (sections J ((-t) +ᵥ p)).map A

variable (g : I → LocalPerm) (x : I → V)

theorem cover (onto : Function.Surjective A.mulVec) (t : ℝ) :
    imageAt J A (frames g x) t ⊔ imageAt J A (frames g (-x)) (-t) = ⊤ := by
  have k := (generates_map (M := J.placeModule.genericFibre) A
    (fun i => J.step ((-t) +ᵥ frame (g i) (x i)))).sup
    (generates_map (M := J.placeModule.genericFibre) A
      (fun i => J.step ((- -t) +ᵥ frame (g i) (-(x i)))))
  have h := power (M := J.placeModule.genericFibre) (col_span onto) ⊤
  rw [Sub.top_pow] at h
  have eq : (fun i => J.step ((-t) +ᵥ frame (g i) (x i)) ⊔
      J.step ((- -t) +ᵥ frame (g i) (-(x i)))) = fun _ => ⊤ :=
    funext fun i => cover_step J _ _ _
  exact k.unique (eq.symm ▸ h)

theorem rank_kernel (t : ℝ) :
    profile J A p t + dim ((sections J ((-t) +ᵥ p)).infKer A) =
      ∑ i, dim (J.step ((-t) +ᵥ p i)) := by
  rw [profile,cutRank,dim_map_add_dim_infKer,sections,dim_box]
  rfl

end HeightGeometry.Windows
