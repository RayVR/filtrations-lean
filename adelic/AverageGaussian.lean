import AveragePairs

/-!
# The exact lower test for a variance mixture

The public definition tests a difference of two expected
maxima at nominal variance twelve. The upper inequality
already follows from support in the unit interval.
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
open Lines
variable (H : GaussianLogVolume O)
  (g : LocalPerm) (ξ : Site →₀ ℝ) (x z : ℝ)
local notation "Q(" ξ ")" => (NNReal.mk (siteVariance ξ) siteVariance_nonneg)
local notation "one₀" => (1 : Matrix Unit Unit O)
local notation "pair(" a "," b ")" =>
  (Sum.elim (fun _ : Unit => (a : Label)) (fun _ : Unit => ((0,b) : Label)))
variable (base : ∀ (g : LocalPerm) (ξ : Site →₀ ℝ) (x z : ℝ),
    H.pairLogVolume (frame g (ξ,x)) z = normalMax Q(ξ) x z)

include base in
theorem scaled_pair (v : ℝ≥0) :
    H.pairLogVolume (changeScale v (frame g (ξ,x))) z = normalMax (v * Q(ξ)) x z := by
  rw [path_frame,base,scaled_variance]

include small base in
theorem mixed_integrable :
    Integrable (fun v => normalMax (v * Q(ξ)) x z) ρ := by
  have h := pair_integrable H.toConvexLogVolume small (frame 1 (ξ,x)) z
  simp_rw [scaled_pair H 1 ξ x z base] at h
  exact h

include small avg base in
theorem mixed_pair :
    (averageConvex H.toConvexLogVolume small avg).pairLogVolume (frame g (ξ,x)) z =
      ∫ v, normalMax (v * Q(ξ)) x z ∂ρ := by
  rw [averaged_pair]
  simp_rw [scaled_pair H g ξ x z base]

def gap (v : ℝ≥0) : ℝ := normalMax (v * 12) 1 0 - normalMax (v * 12) 1 (-5)

def averageGaussian (small : ∀ᵐ v ∂(ρ : Measure ℝ≥0), v ≤ 1)
    (avg : ∀ f : ℝ≥0 → ℝ, Integrable f ρ → L f = ∫ v, f v ∂ρ)
    (base : ∀ (g : LocalPerm) (ξ : Site →₀ ℝ) (x z : ℝ),
    H.pairLogVolume (frame g (ξ,x)) z = normalMax Q(ξ) x z) (lower : Real.exp (-5) ≤ ∫ v, gap v ∂ρ) :
    GaussianLogVolume O where
  toConvexLogVolume := averageConvex H.toConvexLogVolume small avg
  homogeneous := fun {_ _ _ _ p} onto c pos s =>
    averaged_homogeneous p s small avg H onto c pos
  pairLogVolume_zero_le := fun g => averaged_upper small avg H g
  le_pairLogVolume_sub := by
    intro g ξ var
    have eq : Q(ξ) = 12 := by
      apply NNReal.eq
      change siteVariance ξ = ((12:ℝ≥0):ℝ)
      simpa using var
    rw [mixed_pair small avg H g ξ 1 0 base,mixed_pair small avg H g ξ 1 (-5) base,
      ← integral_sub (mixed_integrable small H ξ 1 0 base)
        (mixed_integrable small H ξ 1 (-5) base),eq]
    exact lower

end HeightGeometry.Scales
