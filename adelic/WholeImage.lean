import MeasuredImages

/-!
# Every opposite cut spans the total image

The identity matrix gives the span in the domain. Taking
a linear image preserves that span. No condition on the rank
or image of the matrix is needed.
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

theorem span_image {M : RankModule O} (X Y : M.Sub J) :
    (X ⊔ Y).map p = X.map p ⊔ Y.map p := by
  refine eq_of_forall_ge_iff (fun Z => ?_)
  simp only [Sub.map_le_iff_le_comap,sup_le_iff]

theorem all_columns :
    modularRank A (u.fromCols u) d
      ((cut(A,(frames g z),t)).directSum cut(A,(frames g (-z)),(-t))) =
      modularRank A u d ⊤ := by
  classical
  refine Finset.sum_congr rfl fun w hw => ?_
  have e : orderAt d w ≠ 0 := by
    intro m
    exact Finsupp.mem_support_iff.mp hw (by rw [order_eq,m,Nat.cast_zero])
  let : NeZero (orderAt d w) := ⟨e⟩
  have a := opposite_span A w (1 : Matrix J J (𝓞 K)) g z (n := orderAt d w)
    (fun y => ⟨y,one_mulVec y⟩) t
  rw [Sub.map_one,Sub.map_one] at a
  simp only [imageLength,dite_eq_right e,reduced_sum,← span_image,a,Reduction.app_top]

theorem full_cut :
    cut(A,(0 : J → Label),0) = ⊤ := by
  rw [column_labels,markedBox]
  have e : (fun j : J => mark A (((0 : J → Label) j).1,0 - ((0 : J → Label) j).2)) =
      fun _ => (⊤ : A.M.Sub Unit) := by
    funext j
    change (A.filtration 0).step (0-0) = ⊤
    simp [A.filtration_zero,RealFiltration.step_zero]
  rw [e]
  exact Sub.top_pow

include unit mixed in
theorem all_mixture :
    modularRank B₀ u d ⊤ = modularRank A₀ u d ⊤ := by
  have a := (mixture_rank 0 small avg F ok d u 0 G allowed unit mixed).2
  simpa only [path_zero,full_cut,integral_const,probReal_univ,one_smul] using a

end HeightGeometry.Scales
