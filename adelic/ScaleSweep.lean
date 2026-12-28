import MixtureSweep

/-!
# Simultaneous positive rescaling of columns

Dilation of every label changes the unit on the time axis.
The result holds for all models and all frames.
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

theorem scaled_step (hc : c ≠ 0) :
    cut(A,(c • s),t) = cut(A,s,(t / c)) := by
  rw [column_labels,column_labels,markedBox,markedBox]
  apply congrArg Sub.box
  funext j
  change (A.filtration (c • (s j).1)).step (t-(c:ℝ)*(s j).2) =
    (A.filtration (s j).1).step (t / c - (s j).2)
  rw [A.filtration_nnreal_smul,RealFiltration.step_smul hc,sub_div,
    mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.mpr hc)]

theorem scale_sweep_pos (hc : c ≠ 0) :
    sweep(A,(c • z)) = (c:ℝ) * sweep(A,z) := by
  have e : (fun t => cost₀(A,(c • z),t)) =
      (fun t => cost₀(A,z,((c:ℝ)⁻¹ * t))) := by
    funext b
    have neg : -(c • z) = c • (-z) := by
      change -((c:ℝ) • z) = (c:ℝ) • (-z)
      rw [smul_neg]
    rw [neg,frames_smul,frames_smul,scaled_step _ _ _ _ hc,scaled_step _ _ _ _ hc,
      neg_div,div_eq_inv_mul]
  rw [arithmeticSweep,e]
  have h := Measure.integral_comp_mul_left (fun t => cost₀(A,z,t)) (c:ℝ)⁻¹
  rw [inv_inv,abs_of_nonneg c.coe_nonneg,smul_eq_mul] at h
  exact h

theorem scale_sweep :
    sweep(A,(c • z)) = (c:ℝ) * sweep(A,z) := by
  by_cases h : c = 0
  · have a := scale_sweep_pos d u g 0 A 2 (by norm_num)
    rw [smul_zero,NNReal.coe_ofNat] at a
    rw [h,zero_smul,NNReal.coe_zero,zero_mul]
    linarith only [a]
  exact scale_sweep_pos _ _ _ _ _ _ h

omit [Fintype J] in
theorem no_shifts (h : ∀ j, (z j).2 = 0) :
    line z c = c • z := by
  funext j
  apply Prod.ext
  · rfl
  change (z j).2 = (c:ℝ) * (z j).2
  rw [h,mul_zero]

end HeightGeometry.Scales
