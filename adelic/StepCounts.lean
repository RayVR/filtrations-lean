import LimitCounts

/-!
# The length of a reduced image from local log volumes

Pass from the normalized step in the model to the ray of
lattices at the chosen prime. The congruence count uses
that ray at exactly the requested depth.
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

theorem cut_lattice :
    (L₀).lattice cut(A₀,s,t) n = Subtype.val levels(R(w),normed(N,s,t)) n := by
  rw [column_labels,markedBox]
  change ((L₀).app (Sub.box fun j => F.stepInClosure (normed(N,s,t) j))).1 n = _
  have k := (L₀).isLax.map_box (fun j => F.stepInClosure (normed(N,s,t) j))
  exact congrArg (fun U : (R(w)).placeModule.genericFibre.Sub J => U.1 n)
    (k.trans (congrArg Sub.box (funext (fun j => F.localLattices_step w (normed(N,s,t) j)))))

theorem cut_count_eq [NeZero n] :
    (n:ℝ) * dim ((((L₀).reduction n).app cut(A₀,s,t)).map u) =
      dim₁(R(w),(u.mapAlgebraMap Cl),normed(N,s,t)) := by
  have k := (L₀).conditions_lattice u cut(A₀,s,t) n
  rw [cut_lattice,length_image] at k
  exact (by ring : (n:ℝ) * dim ((((L₀).reduction n).app cut(A₀,s,t)).map u) =
    n * dim ((cut(A₀,s,t)).map (u.mapAlgebraMap K)) -
    n * (dim ((cut(A₀,s,t)).map (u.mapAlgebraMap K)) -
    dim ((((L₀).reduction n).app cut(A₀,s,t)).map u))).trans k.symm

theorem at_order (nz : D ≠ 0) :
    one₀(A₀,s,t) =
      (Subtype.val levels(R(w),normed(N,s,t)) D).conditions
        (u.mapAlgebraMap Cl) (at₀(R(w),(D:ℤ)) I) := by
  let : NeZero D := ⟨nz⟩
  rw [imageLength,dite_eq_right nz]
  exact cut_count_eq s D F ok w u t

end HeightGeometry.Scales
