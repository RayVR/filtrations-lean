import VariableGain

/-!
# Local gain for an arbitrary sequence of integer divisors

The second argument of the divisor pairing has no height
restriction. The local term at each prime uses its own
order of the divisor before passage to the limit.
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
variable (m : ℕ → ℕ) (hm : ∀ k, 0 < m k)
local notation "P" => (movingDivisor X m)
local notation "L" => (heightShare m)
local notation "S(" k ")" => (H(k) + Real.log (m k))

include hm in
theorem moving_charge (x : X) {R ξ w} (h : IsDefinableApproximation R ξ w) :
    Tendsto (fun k => H(k)/S(k) * (X.lattices.pair (divisor (m k : 𝓞 F)).support
      (w k) (fun v => divisor (m k : 𝓞 F) v • x.out k) / H(k)^2)) U
      (𝓝 ((1-L) * (P).pair ξ x)) := by
  have lim := (share_limit m hm).2.2.2
  have excess := moving_limit X m (fun k => S(k)) h.represents x.represents_out lim
  have inner := lim.mul (h.represents.tendsto_inner x.represents_out)
  have eq : (1-L) * (P).pair ξ x =
      (1-L) * (P).excess ξ x + (1-L) * ⟪ξ,x⟫ := by
    rw [BusemannPairing.excess,one_mul]
    ring
  rw [eq]
  refine (excess.add inner).congr fun k => ?_
  rw [← X.pair_eq_of_subset (s := (divisor (m k : 𝓞 F)).support) subset_rfl,
    BusemannPairing.smul_left,NNReal.coe_inv,NNReal.coe_natCast]
  have hp : 0 < H(k) := by positivity
  have imp : 0 ≤ Real.log (m k) := Real.log_nonneg (by exact_mod_cast hm k)
  field_simp
  ring

include hm in
theorem moving_gain (x : X) {y z : X} {a b : ℝ} (hy : HeightLE y a)
    (hz : HeightLE z b) (Λ : ℝ≥0) :
    L * lipschitzHeight Λ (y ∔ z) +
      (1-L) * ((P).pair y x + (P).pair z x - (P).pair (y ∔ z) x) ≤ L * (a+b) := by
  have pos (k : ℕ) : 0 ≤ H(k) / S(k) := by
    have imp : 0 ≤ Real.log (m k) := Real.log_nonneg (by exact_mod_cast hm k)
    positivity
  rw [mul_sub,mul_add]
  exact variable_gain (T := fun u => (1-L) * (P).pair u x)
    pos (share_limit m hm).2.2.1 (moving_charge m hm x) (by fun_prop)
    (fun t u => by rw [BusemannPairing.smul_left,mul_left_comm]) hy hz Λ

end JetGeometry
