import PlaceLimit
import IdealRepresentative

/-!
# Sharp contact at a prescribed place up to a cutoff

An element of the required ideal power suffices for the
lower bound. The upper bound counts the dimension that
can still enter the intersection.
-/

noncomputable section
open NumberField CatZeroCone CatZeroCone.Ultralimit ParabolicBundle LimitBundleFiltration
  FiltrationCone ModP Discrete Discrete.PartitionProfile Filter Topology
  ValuedModule RankModule RealFiltration Matrix
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open IsDedekindDomain Finset
open scoped House
local notation "U" => (hyperfilter ℕ)
local notation "H(" k ")" => ((Nat.factorial k : ℝ))
open MetricLattice CompleteMetricLattice
open Multiplicity (represents_indicators)
local notation "pt(" G ")" => (ofFamily U (fun k => indicator (G k)) : X)
local notation "join(" G "," s ")" => (ofFamily U
  (fun k => indicator (Finset.sup s (fun i => G i k))) : X)
open HeightGeometry
local notation "V" => (HeightOneSpectrum (𝓞 F))
local notation "ref(" B ")" => (ofConst U (indicator B) : X)
local notation "e(" t "," k ")" => (⌊(t : ℝ≥0) * (Nat.factorial k : ℝ≥0)⌋₊)
variable (v : HeightOneSpectrum (𝓞 F))
local notation "L" => (LocalLattices.toIntegralStructure (X.lattices v))
local notation "c(" i "," S "," D ")" =>
  (BusemannPairing.pair (FiltrationPairing.toBusemannPairing
    (PlaceModule.IntegralStructure.pairing (L)))
    (indicator S) (((i:ℕ):ℝ≥0) • indicator D) - ((i:ℕ):ℝ) * dim (S ⊓ D))
variable {A C D : X.M.Sub Unit}
    (ha : IsDefinableFrom X.steps A) (hc : IsDefinableFrom X.steps C)
    (hd : IsDefinableFrom X.steps D) (h : IsCompl A D) (g : IsCompl A C)
local notation "w" => (dim C - dim (C ⊓ D))
local notation "Y(" u "," nz "," k ")" =>
  (Reduction.app (Hom.toReduction (splitScale h ((u k : 𝓞 F):F) (nz k))) C)

include ha hc hd h g in
theorem place_cutoff (u : ℕ → 𝓞 F) (nz : ∀ k, (u k : F) ≠ 0) {a : ℝ≥0}
    (mem : ∀ k, u k ∈ v.asIdeal ^ e(a,k)) {t : ℝ≥0} (le : t ≤ a) :
    contact v pt(fun k => Y(u,nz,k)) ref(D) t = (t:ℝ) * v.normalizedLogNorm * w := by
  let J := (L).index (scaleRow (0 : 𝓞 F)) (splitLift A D C) +
    (L).index (scaleRow (1 : 𝓞 F)) (A.directSum D)
  have lim := place_limit (X := X) v (fun k => Y(u,nz,k)) D t
  have high := (depth_rate t).mul_const w
  have low := high.sub (tendsto_factorial_hyperfilter.const_div_atTop J)
  rw [sub_zero] at low
  have eq : v.pairing.excess pt(fun k => Y(u,nz,k)) (t • ref(D)) = (t:ℝ) * w := by
    refine tendsto_nhds_unique lim
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' low high ?_ ?_)
    · filter_upwards with k
      rw [div_mul_eq_mul_div,← sub_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have dep : u k ∈ v.asIdeal ^ e(t,k) :=
        Ideal.pow_le_pow_right (Nat.floor_mono (mul_le_mul_left le _)) (mem k)
      have hit := place_divisibility (X := X.toAdelicModel) ha hc hd h g v (u k) (nz k) dep
      have meet : dim (Y(u,nz,k) ⊓ D) = dim (C ⊓ D) := splitScale_meet h (nz k)
      rw [meet]
      unfold J
      linarith only [hit]
    filter_upwards with k
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have upper := place_cap (X := X) v Y(u,nz,k) D e(t,k)
    rw [splitScale_meet,Reduction.dim_app] at upper
    rw [splitScale_meet]
    exact upper
  rw [BusemannPairing.excess,one_mul] at eq
  rw [contact,eq]
  ring

include ha hc hd h in
theorem place_price (u : ℕ → 𝓞 F) (nz : ∀ k, (u k : F) ≠ 0) (a : ℝ≥0)
    (size : ∀ k, house (u k:F) ≤ Real.exp ((e(a,k):ℝ) * v.normalizedLogNorm +
      |logDegreeRootDiscr F|)) :
    HeightLE pt(fun k => Y(u,nz,k)) ((a:ℝ) * v.normalizedLogNorm * w) := by
  obtain ⟨K,cost⟩ := split_house_upper (X := X.toAdelicModel) ha hc hd h
  let price := fun k => (e(a,k):ℝ) * v.normalizedLogNorm + |logDegreeRootDiscr F|
  have pos (k : ℕ) : 0 ≤ price k :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) v.normalizedLogNorm_pos.le) (abs_nonneg _)
  have bound (k) := cost (u k) (nz k) (price k) (pos k) (size k)
  have rate : Tendsto (fun k => price k / H(k)) U (𝓝 (a * v.normalizedLogNorm)) := by
    have total := ((depth_rate a).mul_const v.normalizedLogNorm).add
      (tendsto_factorial_hyperfilter.const_div_atTop |logDegreeRootDiscr F|)
    rw [add_zero] at total
    exact total.congr fun k => by rw [div_mul_eq_mul_div,← add_div]
  exact indicator_height_bound (X := X) price (fun k => Y(u,nz,k))
    (fun k => (bound k).1) (represents_indicators _) (E := K) (fun k => (bound k).2) rate

end JetGeometry
