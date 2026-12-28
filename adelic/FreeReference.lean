import MovingGain

/-!
# Height bounds with any second argument of height zero

If the height coefficient vanishes, the same estimate works
for every second argument of finite height. Continuity then
gives equality with the inner product on the closure.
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
theorem divisor_quadratic {y x : X} {a b : ℝ} (hy : HeightLE y a)
    (hx : HeightLE x b) (t : ℝ≥0) :
    t * ((1-L) * (P).excess y x - L * a) ≤
      L * b + (1-L) * ‖y‖ ^ 2 / 2 * (t : ℝ)^2 := by
  have scaled : HeightLE (t • y) (t*a) := by simpa using hy.smul t
  have bound := moving_gain m hm x scaled hx 0
  have share := (share_limit m hm).1
  have sub := (le_add_of_nonneg_left
    (mul_nonneg share.1 lipschitzHeight_nonneg)).trans bound
  have near := mul_le_mul_of_nonneg_left ((P).pair_coneAdd_le (t • y) x)
    (sub_nonneg.mpr share.2)
  rw [BusemannPairing.smul_left] at sub
  rw [CatZeroCone.norm_smul,CatZeroCone.inner_smul_left] at near
  unfold BusemannPairing.excess
  linarith only [sub,near]

include hm in
theorem free_reference {y x : X} {a b : ℝ} (hy : HeightLE y a)
    (hx : HeightLE x b) (free : L * b = 0) :
    (1-L) * (P).excess y x ≤ L * a := by
  have small (t : ℝ) (ht : 0 < t) :
      (1-L) * (P).excess y x ≤ L * a + (1-L) * ‖y‖ ^ 2 / 2 * t := by
    lift t to ℝ≥0 using ht.le
    apply le_of_mul_le_mul_left _ ht
    linarith only [divisor_quadratic m hm hy hx t,free]
  simpa using le_apply_zero small

include hm in
theorem zero_reference {y x : X} {a : ℝ} (hy : HeightLE y a) (hx : HeightLE x 0) :
    (1-L) * (P).excess y x ≤ L * a :=
  free_reference m hm hy hx (mul_zero _)

theorem joint_pair_continuous (B : BusemannPairing X 1) :
    Continuous fun q : X × X => B.pair q.1 q.2 := by
  refine continuous_iff_continuousAt.mpr fun q => ?_
  have err : Tendsto (fun u : X × X =>
      1 * ‖q.2‖ * dist q.1 u.1 + ‖u.1‖ * (1 * dist q.2 u.2)) (𝓝 q) (𝓝 0) := by
    simpa using (show Continuous fun u : X × X =>
      1 * ‖q.2‖ * dist q.1 u.1 + ‖u.1‖ * (1 * dist q.2 u.2) from by
        simp only [CatZeroCone.norm_def]; fun_prop).tendsto q
  exact tendsto_const_nhds.congr_dist (squeeze_zero (fun _ => abs_nonneg _)
    (fun u => B.abs_pair_sub_le q.1 u.1 q.2 u.2) err)

include hm in
theorem dominant_pairing (zero : L = 0) {y x : X}
    (hy : y ∈ closure {v : X | ∃ a, HeightLE v a})
    (hx : x ∈ closure {v : X | ∃ a, HeightLE v a}) :
    (P).pair y x = ⟪y,x⟫ := by
  refine le_antisymm ?_ (by simpa using (P).inner_le y x)
  let V := {v : X | ∃ a, HeightLE v a}
  have bound (q : X × X) (hq : q ∈ V ×ˢ V) : (P).pair q.1 q.2 ≤ ⟪q.1,q.2⟫ := by
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hq
    have le := free_reference m hm ha hb (by rw [zero,zero_mul])
    simpa [zero,BusemannPairing.excess,sub_nonpos] using le
  have cont := joint_pair_continuous (P)
  exact le_on_closure bound cont.continuousOn
    (Continuous.continuousOn (by fun_prop)) (x := (y,x))
    (by rw [closure_prod_eq]; exact ⟨hy,hx⟩)

end JetGeometry
