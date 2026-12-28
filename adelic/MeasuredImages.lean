import MixtureImages

/-!
# Joint measurability of the reduced image length

For fixed time the count is a limit of continuous functions
of the variance. For fixed variance it is antitone and left
continuous. Rational test times give the joint result.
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

open Set
theorem joint_decreasing {X : Type*} [MeasurableSpace X] (f : ℝ → X → ℝ)
    (m : ∀ t, Measurable (f t)) (a : ∀ x, Antitone (fun t => f t x))
    (l : ∀ t x, Tendsto (fun r => f r x) (𝓝[<] t) (𝓝 (f t x))) :
    Measurable fun p : ℝ × X => f p.1 p.2 := by
  refine measurable_of_Iio fun y => ?_
  have eq : (fun p : ℝ × X => f p.1 p.2) ⁻¹' Iio y =
      ⋃ q : ℚ, Ioi (q:ℝ) ×ˢ ((f q) ⁻¹' Iio y) := by
    ext ⟨z,x⟩
    rw [Set.mem_iUnion]
    change f z x < y ↔ ∃ q : ℚ, (q:ℝ) < z ∧ f q x < y
    constructor
    · intro h
      have e := eventually_nhdsWithin_iff.mp ((l z x).eventually (eventually_lt_nhds h))
      obtain ⟨s,hs,op,hz⟩ := eventually_nhds_iff.mp e
      obtain ⟨d,hd,k⟩ := exists_Ioc_subset_of_mem_nhds
        (show s ∈ 𝓝 z from op.mem_nhds hz) (exists_lt z)
      obtain ⟨q,lq,uq⟩ := exists_rat_btwn hd
      exact ⟨q,uq,hs _ (k ⟨lq,uq.le⟩) uq⟩
    rintro ⟨q,lt,e⟩
    exact lt_of_le_of_lt (a x lt.le) e
  rw [eq]
  exact MeasurableSet.iUnion fun q => measurableSet_Ioi.prod (m q measurableSet_Iio)

theorem measure_count :
    Measurable (fun v => dim₁(J₀,p,(path s v))) :=
  measurable_of_tendsto_metrizable (fun k => (before_path J₀ p s n k).measurable)
    (tendsto_pi_nhds.mpr fun v => count_limit J₀ p (path s v) n)

omit [Fintype J] in
theorem commute_normal (v c : ℝ≥0) :
    normed(c,(path s v),t) = path normed(c,s,t) v := by
  funext j
  exact Prod.ext (smul_comm c (NNReal.sqrt v) (s j).1) rfl

theorem measure_length :
    Measurable fun v => one₀(A₀,(path s v),t) := by
  by_cases e : D = 0
  · simp only [imageLength,dite_eq_left e]
    exact measurable_const
  have eq (v : ℝ≥0) :
      one₀(A₀,(path s v),t) =
        (Subtype.val levels(R(w),(path normed(N,s,t) v)) D).conditions
          (u.mapAlgebraMap Cl) (at₀(R(w),(D:ℤ)) I) := by
    rw [← commute_normal]
    exact at_order (path s v) F ok w d u t e
  rw [funext eq]
  exact measure_count (F.Δ w) _ _ D

theorem measure_rank :
    Measurable fun r : ℝ × ℝ≥0 => val₀(A₀,(path s r.2),r.1) := by
  refine joint_decreasing (fun r v => val₀(A₀,(path s v),r)) ?_ ?_ ?_
  · intro r
    exact Finset.measurable_sum _ fun w _ =>
      measurable_const.mul (measure_length s F ok w d u r)
  · intro v a b hab
    exact modular_mono A₀ u d ((Windows.input _ _).antitone_step hab)
  intro r v
  exact (modular_lipschitz A₀ u d).continuous.continuousAt.tendsto.comp
    ((Windows.input _ _).continuousWithinAt_step r)

end HeightGeometry.Scales
