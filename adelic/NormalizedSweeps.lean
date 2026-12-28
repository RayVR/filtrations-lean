import ScaleSweep

/-!
# Passing to the distribution measured in a single frame

The very same mixing law governs the sweep of each integral
matrix with arbitrary frames. Without shifts only its mean
standard deviation enters this formula.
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

variable (A : AdelicModel K) (c : ℝ≥0)
local notation "sweep(" A "," z ")" => (arithmeticSweep A u d g z)

local notation "scaled₀(" v ")" => (line z (NNReal.sqrt v))
local notation "avg₀(" ρ ")" =>
  (∫ v : ℝ≥0, sweep(A₀,scaled₀(v)) ∂(ρ : ProbabilityMeasure ℝ≥0))
local notation "ratio(" ρ ")" =>
  (∫ v : ℝ≥0, ((NNReal.sqrt v):ℝ) ∂(ρ : ProbabilityMeasure ℝ≥0))

theorem dilate_average (ρ : ProbabilityMeasure ℝ≥0) (hc : c ≠ 0) (f : ℝ≥0 → ℝ) :
    (∫ v, f v ∂(dilate ρ c)) = ∫ v, f (c^2*v) ∂ρ := by
  let e : ℝ≥0 ≃ᵐ ℝ≥0 :=
    { toFun := fun v => c^2*v
      invFun := fun v => (c^2)⁻¹ * v
      left_inv := fun _ => inv_mul_cancel_left₀ (pow_ne_zero _ hc) _
      right_inv := fun _ => mul_inv_cancel_left₀ (pow_ne_zero _ hc) _
      measurable_toFun := measurable_const.mul measurable_id
      measurable_invFun := measurable_const.mul measurable_id }
  rw [dilate_map]
  exact integral_map_equiv e f

include unit mixed in
theorem normalized_sweep :
    sweep(B₀,z) = avg₀((dilate ρ C)) := by
  rw [dilate_average C ρ (positive_factor G.toGaussianLogVolume).ne']
  exact (mixture_sweep small avg F ok d u G allowed unit mixed g z).2

theorem average_unshifted (ρ : ProbabilityMeasure ℝ≥0) (h : ∀ j, (z j).2 = 0) :
    (∫ v : ℝ≥0, sweep(A,scaled₀(v)) ∂ρ) = ratio(ρ) * sweep(A,z) := by
  simp_rw [fun v => no_shifts z (NNReal.sqrt v) h,scale_sweep]
  rw [integral_mul_const]

include unit mixed in
theorem unshifted_sweep (h : ∀ j, (z j).2 = 0) :
    sweep(B₀,z) = ratio((dilate ρ C)) * sweep(A₀,z) := by
  rw [normalized_sweep small avg F ok d u G allowed unit mixed g z]
  exact average_unshifted d u g z A₀ _ h

end HeightGeometry.Scales
