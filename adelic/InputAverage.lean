import InputDefect

/-!
# A zero atom reduces the bound on the cost of each input

The same random scale applies at every prime and at the
trivial valuation. The defect is the mean of the defects.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix Filter Topology
  Discrete Discrete.PartitionProfile Gaussian MeasureTheory ProbabilityTheory
open scoped NNReal House
namespace HeightGeometry.Scales
open Gaussian.ConvexLogVolume PlaceModule MetricLattice ValuedLattice
variable {I J K : Type} [Field K] [NumberField K] [Fintype I] [Fintype J]
  (F : LocalLogVolumeFamily K) (p : Matrix I J (𝓞 K)) (s : J → Label) (t : I → Label)
  (D : Finset (HeightOneSpectrum (𝓞 K)))
local notation "Cl" => (𝓞 (AlgebraicClosure K))
local notation "K₀(" p ")" => (Matrix.mapAlgebraMap K p)
local notation "L₀(" p ")" => (Matrix.mapAlgebraMap Cl p)
local notation "main(" F ")" => (GaussianLogVolume.toConvexLogVolume
  (LocalLogVolumeFamily.toGaussianLogVolume F))
local notation "loc(" F "," w ")" => (LocalLogVolumeFamily.Δ F w)
local notation "wt(" w ")" => (HeightOneSpectrum.normalizedLogNorm w)
local notation "box₀(" H "," s ")" => (Sub.box (ConvexLogVolume.lattice H ∘ s))
local notation "cap(" H "," s ")" => (PlaceModule.ball (ConvexLogVolume.placeModule H) 0 J ⊓ box₀(H,s))
local notation "cost(" H "," p "," s "," t ")" =>
  (Sub.conditions cap(H,s) p box₀(H,t))
local notation "post(" H "," p "," s ")" =>
  (LogVolume.vol (ConvexLogVolume.toLogVolume H) (Matrix.bordered p) (Sum.elim 0 s) -
    ∑ j, Prod.snd (s j))
local notation "both(" p ")" => (Matrix.fromRows 1 p)
local notation "scalar(" s ")" => (fun j : J => ((0,min (0:ℝ) (Prod.snd (s j))) : Label))
local notation "debt(" F "," s "," t ")" =>
  (∑ w ∈ D, wt(w) * (cost(main(F),K₀(p),s,t) - cost(loc(F,w),L₀(p),s,t)))
local notation "extra" => ((Fintype.card J : ℝ) * Real.log 2)
local notation "charge" => (Matrix.hadamardSize p)

variable {ρ : ProbabilityMeasure ℝ≥0}
  (small : ∀ᵐ v ∂(ρ : Measure ℝ≥0), v ≤ 1)
  {L : (ℝ≥0 → ℝ) →ₗ[ℝ] ℝ}
  (avg : ∀ f : ℝ≥0 → ℝ, Integrable f ρ → L f = ∫ v, f v ∂ρ)
  {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ} (h : Slopes.Admissible μ)
  (lower : Real.exp (-5) ≤ ∫ v, gap v ∂ρ)
local notation "base" => (Slopes.family h)
local notation "mix" => (integrated small avg h lower)
local notation "atom" => (Measure.real (ρ : Measure ℝ≥0) {0})
local notation "rate" => ((1-atom)*Real.log 2)
local notation "bill(" v ")" => debt(base,(path s v),(path t v))

include small avg h lower in
theorem defect_average : debt(mix,s,t) = ∫ v, bill(v) ∂ρ := by
  classical
  have i := bounded_integral small (meet_continuous main(base) K₀(p) s t)
  have j (w) := bounded_integral small (meet_continuous loc(base,w) L₀(p) s t)
  erw [integral_finsetSum D (fun w _ => (i.sub (j w)).const_mul wt(w))]
  simp only [Pi.sub_apply]
  apply Finset.sum_congr rfl
  intro w _
  rw [integral_const_mul,integral_sub i (j w)]
  exact congrArg (wt(w) * ·) (congrArg₂ (· - ·)
    (meet_average main(base) K₀(p) s t small avg) (meet_average loc(base,w) L₀(p) s t small avg))

include small avg h lower in
theorem weighted_defect :
    debt(mix,s,t) ≤ (Fintype.card J:ℝ) * rate + charge := by
  classical
  have i : Integrable (fun v => bill(v)) ρ := by
    apply integrable_finsetSum
    intro w _
    have i := bounded_integral small (meet_continuous main(base) K₀(p) s t)
    have j := bounded_integral small (meet_continuous loc(base,w) L₀(p) s t)
    exact (i.sub j).const_mul _
  let g := Set.indicator ({0} : Set ℝ≥0) (fun _ => extra)
  have j : Integrable g ρ := (integrable_const _).indicator (measurableSet_singleton 0)
  have b : (fun v => bill(v)) ≤ fun v => extra + charge - g v := by
    intro v
    change bill(v) ≤ extra + charge - g v
    by_cases a : v = 0
    · subst v
      rw [show g 0 = extra by simp [g],add_sub_cancel_left]
      exact zero_loss base p s _ D
    rw [show g v = 0 by simp [g,a],sub_zero]
    exact general_loss base p _ _ D
  rw [defect_average]
  apply le_trans (integral_mono i ((integrable_const _).sub j) b)
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const _) j,integral_const,probReal_univ,one_smul]
  unfold g
  rw [integral_indicator_const _ (measurableSet_singleton 0),smul_eq_mul]
  exact le_of_eq (by ring)

end HeightGeometry.Scales
