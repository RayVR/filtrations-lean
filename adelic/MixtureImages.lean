import StepCounts

/-!
# A formula for local ranks with several frames

The source family is in units with normalizing factor one.
A change of units in the mixture multiplies all variances by
the square of one constant.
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

omit [Fintype J] in
theorem path_normed (c v : ℝ≥0) :
    path normed(c,s,t) v = normed(1,(path s (c^2*v)),t) := by
  funext j
  apply Prod.ext
  · change NNReal.sqrt v • c • (s j).1 =
      (1:ℝ≥0) • NNReal.sqrt (c^2*v) • (s j).1
    rw [one_smul,NNReal.sqrt_mul,NNReal.sqrt_sq,smul_comm,mul_smul]
  rfl

include unit mixed in
theorem mixture_length (nz : D ≠ 0) :
    Integrable (fun v => orig(w,v)) ρ ∧ bar(w) = ∫ v, orig(w,v) ∂ρ := by
  have e := after_averaged (F.Δ w) (u.mapAlgebraMap Cl) normed(C,s,t) small avg D
  have i := after_integrable (F.Δ w) (u.mapAlgebraMap Cl) normed(C,s,t) D ρ
  simp_rw [path_normed] at e i
  simp_rw [at_order _ _ ok w _ _ _ nz,at_order _ _ allowed w _ _ _ nz,unit]
  erw [← mixed w] at e
  exact ⟨i,e⟩

include unit mixed in
theorem mixture_rank :
    Integrable (fun v => val₀(A₀,s₁(v),t)) ρ ∧
      val₀(B₀,s,t) = ∫ v, val₀(A₀,s₁(v),t) ∂ρ := by
  have h (w : HeightOneSpectrum (𝓞 K)) (hw : w ∈ span₀) :
      Integrable (fun v => orig(w,v)) ρ ∧ bar(w) = ∫ v, orig(w,v) ∂ρ := by
    apply mixture_length s small avg F ok w d u t G allowed unit mixed
    exact fun e => Finsupp.mem_support_iff.mp hw (by rw [order_eq,e,Nat.cast_zero])
  have i (w : HeightOneSpectrum (𝓞 K)) (hw : w ∈ span₀) :
      Integrable (fun v => w.normalizedLogNorm * orig(w,v)) ρ :=
    (h w hw).1.const_mul _
  unfold modularRank
  refine ⟨integrable_finsetSum _ i,?_⟩
  rw [integral_finsetSum _ i]
  exact Finset.sum_congr rfl fun w hw => by rw [integral_const_mul,(h w hw).2]

end HeightGeometry.Scales
