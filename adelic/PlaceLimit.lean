import DepthCell

/-!
# Integer depths at a single finite place

Round the depth down at each stage. The index of the
addition map gives the excess. The ordinary intersection
contributes exactly the term that must be subtracted.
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

theorem place_limit (S : ℕ → X.M.Sub Unit) (D : X.M.Sub Unit) (t : ℝ≥0) :
    Tendsto (fun k => c(e(t,k),S k,D) / H(k)) U (𝓝 (v.pairing.excess pt(S) (t • ref(D)))) := by
  have limit := Multiplicity.index_limit L S (fun _ => D) NNReal.factorial_pos
    (fun k => e(t,k)) (rounded_factorial_ratio t)
  rw [BusemannPairing.excess,one_mul]
  refine limit.congr fun k => ?_
  rw [← Multiplicity.pair_index,CatZeroCone.inner_smul_right,inner_indicator_indicator,
    NNReal.coe_natCast,NNReal.coe_natCast]

theorem place_cap (S D : X.M.Sub Unit) (n : ℕ) :
    c(n,S,D) ≤ (n:ℝ) * (dim S - dim (S ⊓ D)) := by
  obtain rfl | pos := Nat.eq_zero_or_pos n
  · simp [BusemannPairing.zero_right]
  lift n to ℕ+ using pos
  rw [pair_reduced,mul_sub]
  apply sub_le_sub _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (dim_mono inf_le_left).trans_eq (((L).reduction n).dim_app S)

theorem depth_rate (t : ℝ≥0) :
    Tendsto (fun k => (e(t,k) : ℝ) / H(k)) U (𝓝 (t : ℝ)) := by
  simpa only [NNReal.coe_div,NNReal.coe_natCast] using
    (NNReal.tendsto_coe.mpr (rounded_factorial_ratio t))

end JetGeometry
