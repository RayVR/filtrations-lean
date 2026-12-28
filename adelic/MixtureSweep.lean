import MixtureCuts

/-!
# Superposition of arithmetic sweeps

The average of the local volumes determines the average of the
whole sweep. The labels can have distinct frames, real shifts,
and a positive probability of variance zero.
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


open Gaussian.ConvexLogVolume PlaceModule MetricLattice ValuedLattice
variable (n : ℕ)
local notation "at₀(" H "," t ")" =>
  (PlaceModule.ball (ConvexLogVolume.placeModule H) t)
local notation "conv(" H "," s "," c ")" =>
  (at₀(H,0) J ⊓ Sub.box (ConvexLogVolume.lattice H ∘ (c • s)))
local notation "levels(" H "," s ")" =>
  (Sub.box (fun j => ConvexLogVolume.step H (s j)))
local notation "dim₀(" H "," p "," s "," c ")" =>
  (Sub.conditions conv(H,s,c) p (at₀(H,(n:ℤ)) I))
local notation "dim₁(" H "," p "," s ")" =>
  (Sub.conditions (Subtype.val levels(H,s) n) p (at₀(H,(n:ℤ)) I))

open Tower AdelicModel Gaussian.RankFamily
variable {K : Type} [Field K] [NumberField K]
  (F : LocalLogVolumeFamily K) {η : F.model.Definable → ℝ} (ok : Prices.Allowed F.localLattices η)
  (w : HeightOneSpectrum (𝓞 K)) (d : ℕ+) (u : Matrix I J (𝓞 K)) (t : ℝ)
local notation "Cl" => (𝓞 (AlgebraicClosure K))
local notation "R(" w ")" => (LocalLogVolumeFamily.Δ F w)
local notation "L₀" => (LocalLattices.toIntegralStructure (F.localLattices w))
local notation "D" => (orderAt d w)
local notation "N" => (GaussianLogVolume.normalizingFactor (LocalLogVolumeFamily.toGaussianLogVolume F))
local notation "A₀" => (Prices.realize F ok)
local notation "cut(" A "," s "," t ")" =>
  (RealFiltration.step (Windows.input (AdelicModel.toGaussianModel A) s) t)
local notation "normed(" c "," s "," t ")" =>
  (fun j => ((c:ℝ≥0) • Prod.fst (s j),-(t-Prod.snd (s j))))
local notation "val₀(" A "," s "," t ")" => (modularRank A u d cut(A,s,t))
local notation "one₀(" A "," s "," t ")" => (imageLength A w u d cut(A,s,t))

variable (G : LocalLogVolumeFamily K) {ε : G.model.Definable → ℝ}
  (allowed : Prices.Allowed G.localLattices ε) (unit : F.normalizingFactor = 1)
  (mixed : ∀ v, G.Δ v = averageConvex (F.Δ v) small avg)
local notation "B₀" => (Prices.realize G allowed)
local notation "C" => (GaussianLogVolume.normalizingFactor (LocalLogVolumeFamily.toGaussianLogVolume G))
local notation "s₁(" v ")" => (path s ((C)^2*v))
local notation "orig(" w "," v ")" => (imageLength A₀ w u d cut(A₀,s₁(v),t))
local notation "bar(" w ")" => (imageLength B₀ w u d cut(B₀,s,t))
local notation "span₀" => (Finsupp.support (divisor (d:𝓞 K)))

variable (g : J → LocalPerm) (z : J → V)
local notation "cut₀(" A "," u "," a "," b "," t ")" =>
  (cutValue A u u d cut(A,a,t) cut(A,b,(-t)))
local notation "cost₀(" A "," z "," t ")" =>
  cut₀(A,u,(frames g z),(frames g (-z)),t)
local notation "factor₀(" v ")" => (NNReal.sqrt ((C)^2*v))
local notation "scaled(" v ")" => (line z factor₀(v))
local notation "cost₁(" v "," t ")" => cost₀(A₀,scaled(v),t)
local notation "size₀" => (Real.log d * Fintype.card I)

include unit mixed in
theorem mixture_sweep :
    Integrable (fun v => arithmeticSweep A₀ u d g scaled(v)) ρ ∧
    arithmeticSweep B₀ u d g z = ∫ v, arithmeticSweep A₀ u d g scaled(v) ∂ρ := by
  let f (t : ℝ) (v : ℝ≥0) := cost₁(v,t)
  have k (t : ℝ) := mixture_cut small avg F ok d u t G allowed unit mixed g z
  have m := cost_measurable F ok d u G g z
  have i : Integrable (Function.uncurry f) (volume.prod (ρ : Measure ℝ≥0)) := by
    refine (integrable_prod_iff m.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun t => (k t).1,?_⟩
    refine (cut_integrable B₀ u u d (Windows.input _ (frames g z))
      (Windows.input _ (frames g (-z)))).congr (Eventually.of_forall fun t => ?_)
    refine (k t).2.trans (integral_congr_ae (Eventually.of_forall fun v => ?_))
    exact (Real.norm_of_nonneg (cut_bounds A₀ u u d _ _).1).symm
  refine ⟨i.integral_prod_right,?_⟩
  exact (integral_congr_ae (Eventually.of_forall fun t => (k t).2)).trans
    (integral_integral_swap i)

end HeightGeometry.Scales
