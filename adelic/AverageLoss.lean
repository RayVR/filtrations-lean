import AverageGaussian

/-!
# Local orders and the product inequality

The profile change fixes labels of constant value. At every prime
it preserves the order test. Averaging at all places with one
measure preserves the bound on the total loss.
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
variable {K : Type} [Field K] [NumberField K] (F : LocalLogVolumeFamily K)
local notation "Pl" => (HeightOneSpectrum (𝓞 K))
local notation "Cl" => (𝓞 (AlgebraicClosure K))

omit [Fintype J] in
theorem path_const (v : ℝ≥0) (y : ℝ) :
    path (fun _ : J => ((0,y) : Label)) v = fun _ => (0,y) :=
  funext fun _ => Prod.ext (smul_zero _) rfl

include small avg in
theorem order (u : O) (e : ℝ) (h : J₀.HasOrderGE u e) :
    (averageConvex J₀ small avg).HasOrderGE u e := by
  unfold LogVolume.HasOrderGE
  apply congrArg L
  funext v
  change J₀.vol (u • one₀).bordered (path pair(0,(-e)) v) =
    J₀.vol one₀ (path (fun _ : Unit => ((0,-e) : Label)) v)
  have zero : changeScale v 0 = 0 := Prod.ext (smul_zero _) rfl
  rw [path_pair,zero,path_const]
  exact h

include small avg in
theorem loss (P : Finset Pl) (p : Matrix I J (𝓞 K)) (onto : Function.Surjective p.mulVec) :
    ∑ w ∈ P, w.normalizedLogNorm *
      ((averageConvex F.toConvexLogVolume small avg).vol (p.mapAlgebraMap K) s -
        (averageConvex (F.Δ w) small avg).vol (p.mapAlgebraMap Cl) s) ∈
        Set.Icc 0 (∑ i, Real.log (Tensor.mass (p i))) := by
  let f (w : Pl) (v : ℝ≥0) := w.normalizedLogNorm *
    (F.vol (p.mapAlgebraMap K) (path s v) - (F.Δ w).vol (p.mapAlgebraMap Cl) (path s v))
  have i₀ : Function.Surjective (p.mapAlgebraMap K).mulVec :=
    mulVec_surjective_map (algebraMap (𝓞 K) K) onto
  have i₁ : Function.Surjective (p.mapAlgebraMap Cl).mulVec :=
    mulVec_surjective_map (algebraMap (𝓞 K) Cl) onto
  have int (w : Pl) : Integrable (f w) ρ :=
    ((volume_integrable F.toConvexLogVolume _ s small i₀).sub
      (volume_integrable (F.Δ w) _ s small i₁)).const_mul _
  have e (w : Pl) :
      w.normalizedLogNorm *
        ((averageConvex F.toConvexLogVolume small avg).vol (p.mapAlgebraMap K) s -
        (averageConvex (F.Δ w) small avg).vol (p.mapAlgebraMap Cl) s) = ∫ v, f w v ∂ρ := by
    unfold averageConvex f
    dsimp only
    rw [averaged _ _ _ small avg i₀,averaged _ _ _ small avg i₁,
      integral_const_mul,integral_sub (volume_integrable _ _ _ small i₀)
        (volume_integrable _ _ _ small i₁)]
  simp_rw [e]
  rw [← integral_finsetSum _ (fun w _ => int w)]
  have h (v) := F.sum_loss_mem_Icc P onto (path s v)
  refine ⟨integral_nonneg (fun v => (h v).1),?_⟩
  refine (integral_mono (integrable_finsetSum _ (fun w _ => int w)) (integrable_const _)
    (fun v => (h v).2)).trans_eq ?_
  rw [integral_const,probReal_univ,one_smul]

end HeightGeometry.Scales
