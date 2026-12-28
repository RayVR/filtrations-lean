import WholeImage

/-!
# Mixing across a cut

The dimension of the combined image is independent of the cut.
The forward image and the reverse image are counted separately.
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

omit [Fintype J] in
theorem line_neg (c : ℝ) : line (-z) c = -line z c := by
  funext j
  exact Prod.ext (smul_neg c _) rfl

theorem reduce_cut (A : AdelicModel K) :
    cost₀(A,z,t) =
      val₀(A,(frames g z),t) + val₀(A,(frames g (-z)),(-t)) - modularRank A u d ⊤ := by
  rw [cut_identity,all_columns d u t g z A]

theorem cost_measurable :
    Measurable fun r : ℝ × ℝ≥0 => cost₁(r.2,r.1) := by
  have a := (measure_rank (frames g z) F ok d u).comp
    (show Measurable (fun r : ℝ × ℝ≥0 => (r.1,(C)^2*r.2)) by fun_prop)
  have b := (measure_rank (frames g (-z)) F ok d u).comp
    (show Measurable (fun r : ℝ × ℝ≥0 => (-r.1,(C)^2*r.2)) by fun_prop)
  simp only [Function.comp_def,path_frames,line_neg] at a b
  simp_rw [reduce_cut d u _ g _]
  exact (a.add b).sub measurable_const

include unit mixed in
theorem mixture_cut :
    Integrable (fun v => cost₁(v,t)) ρ ∧ cost₀(B₀,z,t) = ∫ v, cost₁(v,t) ∂ρ := by
  have p := mixture_rank (frames g z) small avg F ok d u t G allowed unit mixed
  have q := mixture_rank (frames g (-z)) small avg F ok d u (-t) G allowed unit mixed
  simp only [path_frames,line_neg] at p q
  simp_rw [reduce_cut d u _ g _]
  refine ⟨(p.1.add q.1).sub (integrable_const _),?_⟩
  rw [integral_sub (f := fun v => val₀(A₀,(frames g scaled(v)),t) +
    val₀(A₀,(frames g (-scaled(v))),(-t))) (p.1.add q.1) (integrable_const _),
    integral_add p.1 q.1,integral_const,probReal_univ,one_smul,p.2,q.2,
    all_mixture small avg F ok d u G allowed unit mixed]

end HeightGeometry.Scales
