import PowerDepth

/-!
# A single depth in the public pairing

The first argument follows a rational line. The second
argument stays at the endpoint of that line. The contact
increases up to a prescribed depth and then stays constant.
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
variable {p : ℕ}
local notation "e(" t "," k ")" => (⌊(t : ℝ≥0) * (Nat.factorial k : ℝ≥0)⌋₊)
local notation "P(" t ")" => (fun k : ℕ => p^e(t,k))

theorem rounded_factorial_ratio (a : ℝ≥0) :
    Tendsto (fun k => (e(a,k):ℝ≥0) / (k.factorial:ℝ≥0)) U (𝓝 a) :=
  Multiplicity.rounded_depth NNReal.factorial_pos
    (NNReal.tendsto_coe_atTop.mp (by simpa using tendsto_factorial_hyperfilter)) a

theorem depth_gcd (p : ℕ) (a t : ℝ≥0) (k : ℕ) :
    Nat.gcd (p^e(t,k)) (p^e(a,k)) = p^e(min t a,k) := by
  rcases le_total t a with le | le
  · rw [min_eq_left le]
    exact Nat.gcd_eq_left (pow_dvd_pow _ (Nat.floor_mono (mul_le_mul_left le _)))
  rw [min_eq_right le]
  exact Nat.gcd_eq_right (pow_dvd_pow _ (Nat.floor_mono (mul_le_mul_left le _)))

theorem depth_cell (hp : 0 < p) {A C D : X.M.Sub Unit}
    (ha : IsDefinableFrom X.steps A) (hc : IsDefinableFrom X.steps C)
    (hd : IsDefinableFrom X.steps D) (h : IsCompl A D) (g : IsCompl A C)
    (a : ℝ≥0) :
    let r := dim C - dim (C ⊓ D)
    ∃ Y : ℕ → X.M.Sub Unit, (∀ k, Y k ≤ C ⊔ D) ∧
      HeightLE pt(Y) (a * Real.log p * r) ∧
      ∀ t : ℝ≥0, (X.divisorPairing p).excess pt(Y)
        (t • (ofConst U (indicator D) : X)) = (min t a : ℝ≥0) * Real.log p * r := by
  intro r
  have pos (k : ℕ) : 0 < P(a) k := pow_pos hp _
  have nz (k : ℕ) := Nat.cast_ne_zero (R := F) |>.mpr (pos k).ne'
  let Y := fun k => (splitScale h _ (nz k)).app C
  have rep := splitEquiv_indicator h _ nz C
  have eq := (represents_indicators Y).unique rep fun _ => rfl
  refine ⟨Y,fun k => (splitScale_interval h (nz k)).2,?_,?_⟩
  · rw [eq]
    exact (profile_height ha hc hd h g P(a) pos (power_rate p (rounded_factorial_ratio a)) _).mpr le_rfl
  intro t
  rw [eq,public_power hp (rounded_factorial_ratio t)]
  have lim := divisor_profile ha hc hd h g P(a) pos P(t) (fun _ => pow_pos hp _)
    (fun k => H(k)) tendsto_factorial_hyperfilter (power_rate p (rounded_factorial_ratio t))
  refine tendsto_nhds_unique lim (((power_rate p (rounded_factorial_ratio (min t a))).mul_const r).congr
    fun k => ?_)
  rw [depth_gcd]

end JetGeometry
