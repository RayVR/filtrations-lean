import VolumeIntegral

/-!
# The log volume of a mixture

Multiply the profile of every column by the same square root.
Leave all shifts unchanged. Integrate the resulting log volume.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix Filter Topology
  Discrete Discrete.PartitionProfile Gaussian MeasureTheory ProbabilityTheory
open scoped NNReal House

namespace HeightGeometry.Scales
variable {O : Type} [CommRing O] {I J : Type} [Fintype I] [Fintype J]
  (J₀ : ConvexLogVolume O) (p : Matrix I J O) (s : J → Label)
  {ρ : ProbabilityMeasure ℝ≥0}
  (small : ∀ᵐ v ∂(ρ : Measure ℝ≥0), v ≤ 1)
  {L : (ℝ≥0 → ℝ) →ₗ[ℝ] ℝ}
  (avg : ∀ f : ℝ≥0 → ℝ, Integrable f ρ → L f = ∫ v, f v ∂ρ)
local notation "V" => ((Site →₀ ℝ) × ℝ)

omit [Fintype I] [Fintype J] in
theorem path_sum (x : I → Label) (y : J → Label) (v : ℝ≥0) :
    path (x ⊕ᵥ y) v = (path x v ⊕ᵥ path y v) := by
  funext i
  cases i <;> rfl

omit [Fintype I] [Fintype J] in
theorem path_order (v : ℝ≥0) {t : I → Label} (h : p.RespectsLabels s t) :
    p.RespectsLabels (path s v) (path t v) := by
  intro i j ne
  have e : (s j).1 = (t i).1 := (h i j ne).1
  exact ⟨congrArg (NNReal.sqrt v • ·) e,(h i j ne).2⟩

include avg in
theorem avg_mono {f g : ℝ≥0 → ℝ} (u : Integrable f ρ) (w : Integrable g ρ)
    (le : ∀ v, f v ≤ g v) : L f ≤ L g := by
  rw [avg _ u,avg _ w]
  exact integral_mono u w le

def averageVolume (small : ∀ᵐ v ∂(ρ : Measure ℝ≥0), v ≤ 1)
    (avg : ∀ f : ℝ≥0 → ℝ, Integrable f ρ → L f = ∫ v, f v ∂ρ) : LogVolume O Label where
  vol _ _ _ _ p x := L (fun v => J₀.vol p (path x v))
  mul_mul_le := by
    intro _ _ _ _ _ _ _ _ l p q x y le e hp hq
    apply avg_mono avg (volume_integrable J₀ _ y small hq)
      (volume_integrable J₀ _ x small hp)
    exact fun v => J₀.mul_mul_le l q (path_order q y v le) e hp hq
  add_le := by
    intro _ _ _ _ _ _ _ _ p w q x y hp hq
    rw [← _root_.map_add]
    refine avg_mono avg ((volume_integrable J₀ _ x small hp).add
      (volume_integrable J₀ _ y small hq)) (volume_integrable J₀ _ _ small
        (mulVec_surjective_fromBlocks_zero₂₁ hp hq)) fun v => ?_
    rw [path_sum]
    exact J₀.add_le w _ _ hp hq
  fromBlocks_eq := by
    intro _ _ _ _ _ _ _ _ p q x y
    rw [← _root_.map_add]
    apply congrArg L
    funext v
    rw [path_sum,J₀.fromBlocks_eq]
    rfl

include small avg in
theorem averaged (onto : Function.Surjective p.mulVec) :
    (averageVolume J₀ small avg).vol p s = ∫ v, J₀.vol p (path s v) ∂ρ :=
  avg _ (volume_integrable J₀ p s small onto)

end HeightGeometry.Scales
