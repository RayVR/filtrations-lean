import IndicatorHeights
import DivisorProfile

/-!
# A fixed divisor at a variable depth

At each stage a power of the divisor multiplies the depth
of the second filtration. The formula also holds for
arbitrary real depths after the limit.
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

theorem divisor_power {u : 𝓞 F} (hu : u ≠ 0) (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    divisor (u^n) v = (n:ℝ≥0) * divisor u v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,divisor_mul (mul_ne_zero (pow_ne_zero _ hu) hu),Finsupp.add_apply,
      ih,Nat.cast_succ,add_mul,one_mul]

theorem pairing_power {u : 𝓞 F} (hu : u ≠ 0) (n : ℕ) (y x : X.M.Filtration) :
    (X.pairing (u^n)).pair y x = (X.pairing u).pair y ((n:ℝ≥0) • x) := by
  classical
  let s := (divisor (u^n)).support ∪ (divisor u).support
  have left : (divisor (u^n)).support ⊆ s := Finset.subset_union_left
  have right : (divisor u).support ⊆ s := Finset.subset_union_right
  simp only [X.pair_eq_of_subset left,X.pair_eq_of_subset right,
    GlobalLattices.pair,Filtration.pow_unit,divisor_power hu,smul_smul,mul_comm (n:ℝ≥0)]

theorem power_rate (p : ℕ) {n : ℕ → ℕ} {a : ℝ≥0}
    (lim : Tendsto (fun k => (n k:ℝ≥0) / (k.factorial:ℝ≥0)) U (𝓝 a)) :
    Tendsto (fun k => Real.log ((p^(n k) : ℕ) : ℝ) / H(k)) U (𝓝 (a * Real.log p)) := by
  refine ((NNReal.continuous_coe.continuousAt.tendsto.comp lim).mul_const (Real.log p)).congr
    fun k => ?_
  simp only [Function.comp_apply,NNReal.coe_div,NNReal.coe_natCast,Nat.cast_pow,Real.log_pow]
  ring

theorem public_power {p : ℕ} (hp : 0 < p) {n : ℕ → ℕ} {a : ℝ≥0}
    (lim : Tendsto (fun k => (n k:ℝ≥0) / (k.factorial:ℝ≥0)) U (𝓝 a)) (y x : X) :
    (X.divisorPairing p).excess y (a • x) =
      a * Real.log p * (movingDivisor X (fun k => p^(n k))).excess y x := by
  have rep := Multiplicity.variable_depth x.represents_out lim
  have base := (X.pairing p).tendsto_atScales NNReal.factorial_pos y.represents_out rep
  have pub := base.sub ((y.represents_out.tendsto_inner rep).const_mul
    (normalizedLogAbsNorm ((p : 𝓞 F) : F)))
  have mov := moving_limit X (fun k => p^(n k)) (fun k => H(k)) y.represents_out
    x.represents_out (power_rate p lim)
  refine tendsto_nhds_unique (pub.congr fun k => ?_) mov
  have nz := (NNReal.factorial_pos k).ne'
  rw [Nat.cast_pow,pairing_power (Nat.cast_ne_zero.mpr hp.ne'),smul_smul,mul_div_cancel₀ _ nz,
    CatZeroCone.inner_smul_right]
  have norm : normalizedLogAbsNorm ((p : 𝓞 F) : F) = Real.log p := by simp
  simp only [NNReal.coe_natCast,NNReal.coe_div,Nat.cast_pow,Real.log_pow,norm]
  ring

end JetGeometry
