import MovingDivisor
import DivisorFlag

/-!
# A moving divisor gives a lower bound for height

The bound survives changes of representative, passage
to the closed set of height bounds, and a different
permutation of the coordinates at each stage.
-/

noncomputable section
open Discrete Discrete.PartitionProfile NumberField IsDedekindDomain ValuedModule RankModule MetricLattice RealFiltration
  CatZeroCone CatZeroCone.Ultralimit FiltrationCone Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
variable {D : X.M.Sub Unit} (hd : IsDefinableFrom X.steps D)
  (n : ℕ → ℕ) {a : ℝ}
  (rate : Tendsto (fun k => Real.log (n k) / k.factorial) (hyperfilter ℕ) (𝓝 a))
local notation "d₀" => (ofConst (hyperfilter ℕ) (indicator D) : X)

private theorem divide_flag {m b P L w u h E R : ℝ} (pos : 0 < m)
    (price : P - L * w ≤ h + E * (m * R)) (low : h / m ^ 2 ≤ b)
    (eq : u = m⁻¹ * (P - L * w)) :
    u / m ≤ b + E * R / m := by
  rw [eq]
  rw [sq] at low
  field_simp at low ⊢
  linarith only [low,price]

include hd in
theorem moving_scaled_bound (s : ℕ → ℝ) (large : Tendsto s (hyperfilter ℕ) atTop)
    {l : ℝ} (left : Tendsto (fun k : ℕ => k.factorial / s k) (hyperfilter ℕ) (𝓝 l))
    (right : Tendsto (fun k => Real.log (n k) / s k) (hyperfilter ℕ) (𝓝 a))
    {y : X} {b : ℝ} (hy : HeightLE y b) :
    a * (movingDivisor X n).excess y d₀ ≤ l * b := by
  obtain ⟨E,price⟩ := divisor_flag hd
  have goal : (y,b) ∈ {v : X × ℝ | a * (movingDivisor X n).excess v.1 d₀ ≤ l * v.2} := by
    refine closure_minimal ?_ (isClosed_le (by unfold BusemannPairing.excess; fun_prop)
      (by fun_prop)) (HeightGeometry.height_iff_closure.mp hy)
    rintro ⟨x,c⟩ mem
    change a * (movingDivisor X n).excess x d₀ ≤ l * c
    obtain ⟨R,w,hw,cost⟩ := mem
    have lim := moving_limit X n s hw.represents (Represents.const (indicator D)) right
    have err := tendsto_factorial_hyperfilter.const_div_atTop (E*R)
    have cap := left.mul (err.const_add c)
    rw [add_zero] at cap
    refine le_of_tendsto_of_tendsto lim cap ?_
    filter_upwards [cost,large.eventually (eventually_gt_atTop 0)] with k low pos
    have stage := price (n k) (w k) _ (hw.hasIntegerJumps k) (hw.stepsIn k)
    rw [Nat.cast_mul] at stage
    rw [show ∀ z : ℝ, z / s k = k.factorial / s k * (z / k.factorial) by
      intro z; field_simp]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine divide_flag (by positivity) stage low ?_
    simp only [BusemannPairing.smul_left,CatZeroCone.inner_smul_left,NNReal.coe_inv,
      NNReal.coe_natCast]
    ring
  exact goal

include hd rate in
theorem moving_bound {y : X} {b : ℝ} (hy : HeightLE y b) :
    a * (movingDivisor X n).excess y d₀ ≤ b := by
  have self : Tendsto (fun k : ℕ => (k.factorial:ℝ) / k.factorial)
      (hyperfilter ℕ) (𝓝 1) :=
    tendsto_const_nhds.congr fun _ => (div_self (by positivity)).symm
  simpa only [one_mul] using moving_scaled_bound hd n (fun k => k.factorial)
    tendsto_factorial_hyperfilter self rate hy

theorem moving_excess_relabel (g : ℕ → LocalPerm) (y x : X) :
    (movingDivisor X n).excess (relabelEquiv X g y) (relabelEquiv X g x) =
      (movingDivisor X n).excess y x := by
  have emb : IsConeEmbedding (relabelEquiv X g) :=
    actions_embedding X (fun k => GaussianModel.action X.toGaussianModel
      (Symmetry.ofLocalPerm (g k)))
  rw [BusemannPairing.excess,BusemannPairing.excess,moving_relabel,emb.map_inner]

include hd in
theorem moving_test (g : ℕ → LocalPerm) (s : ℕ → ℝ)
    (large : Tendsto s (hyperfilter ℕ) atTop)
    {l : ℝ} (left : Tendsto (fun k : ℕ => k.factorial / s k) (hyperfilter ℕ) (𝓝 l))
    (right : Tendsto (fun k => Real.log (n k) / s k) (hyperfilter ℕ) (𝓝 a))
    {y : X} {b : ℝ} (hy : HeightLE y b) :
    a * (movingDivisor X n).excess y ((relabelEquiv X g).symm d₀) ≤ l * b := by
  rw [← moving_excess_relabel n g,Equiv.apply_symm_apply]
  exact moving_scaled_bound hd n s large left right ((relabel_height X g _ _).mpr hy)

end JetGeometry
