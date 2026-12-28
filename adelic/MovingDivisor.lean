import RelabelHeight
import New.Model.Adelic.LocalPairing

/-!
# Vary the divisor before the limit

The integer can change at every stage. Divide its pairing
by its logarithm. At logarithm zero use the ordinary
inner product, so the normalized pairing has weight one.
-/

noncomputable section
open Discrete Discrete.PartitionProfile NumberField IsDedekindDomain ValuedModule RankModule MetricLattice RealFiltration
  CatZeroCone CatZeroCone.Ultralimit FiltrationCone Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] (X : FiltrationCone F)

private def normalizedPair (n : ℕ) : BusemannPairing X.M.Filtration 1 :=
  if h : 0 < Real.log n then
    ((X.pairing n).scale 1 (c := (Real.log n)⁻¹) (inv_nonneg.mpr h.le)
      (by simp [inv_mul_cancel₀ h.ne'])).toBusemannPairing
  else .ofPoint 0

theorem normalizedPair_value (n : ℕ) (y x : X.M.Filtration) :
    Real.log n * (normalizedPair X n).pair y x = (X.pairing n).pair y x := by
  unfold normalizedPair
  split
  next h =>
    change Real.log n * ((Real.log n)⁻¹ * (X.pairing n).pair y ((1 : ℝ≥0) • x)) = _
    rw [one_smul,mul_inv_cancel_left₀ h.ne']
  next h =>
    have zero : Real.log n = 0 := by
      apply le_antisymm (not_lt.mp h)
      obtain rfl | pos := Nat.eq_zero_or_pos n
      · simp
      exact Real.log_nonneg (by exact_mod_cast pos)
    have abs := (X.pairing n).abs_pair_le y x
    simp [zero] at abs
    simp [zero,abs]

def movingDivisor (n : ℕ → ℕ) : BusemannPairing X 1 :=
  BusemannPairing.ultralimit (hyperfilter ℕ) (fun k => normalizedPair X (n k))

variable (n : ℕ → ℕ) {w z : ℕ → X.M.Filtration} {y x : X}

theorem moving_trivial (hm : ∀ᶠ k in hyperfilter ℕ, n k ≤ 1) (y x : X) :
    (movingDivisor X n).pair y x = ⟪y,x⟫ := by
  have lim := BusemannPairing.tendsto_pair (fun k => normalizedPair X (n k))
    y.represents_out x.represents_out
  refine tendsto_nhds_unique lim ((y.represents_out.tendsto_inner x.represents_out).congr' ?_)
  filter_upwards [hm] with k hk
  have eq : n k = 0 ∨ n k = 1 := by omega
  rcases eq with e | e <;> simp [e,normalizedPair,BusemannPairing.ofPoint]

theorem moving_pair_limit (hw : Represents w y) (hz : Represents z x)
    (large : ∀ᶠ k in hyperfilter ℕ, 0 < Real.log (n k)) :
    Tendsto (fun k => (X.pairing (n k)).pair (w k) (z k) / Real.log (n k)) (hyperfilter ℕ)
      (𝓝 ((movingDivisor X n).pair y x)) := by
  refine (BusemannPairing.tendsto_pair (fun k => normalizedPair X (n k)) hw hz).congr' ?_
  filter_upwards [large] with k hk
  rw [← normalizedPair_value,mul_div_cancel_left₀ _ hk.ne']

theorem moving_limit (s : ℕ → ℝ) (hw : Represents w y) (hz : Represents z x)
    {a : ℝ} (rate : Tendsto (fun k => Real.log (n k) / s k) (hyperfilter ℕ) (𝓝 a)) :
    Tendsto (fun k => ((X.pairing (n k)).pair (w k) (z k) -
      Real.log (n k) * ⟪w k,z k⟫) / s k) (hyperfilter ℕ)
      (𝓝 (a * (movingDivisor X n).excess y x)) := by
  have lim := BusemannPairing.tendsto_pair (fun k => normalizedPair X (n k)) hw hz
  rw [BusemannPairing.excess,one_mul]
  refine (rate.mul (lim.sub (hw.tendsto_inner hz))).congr fun k => ?_
  rw [← normalizedPair_value]
  ring

theorem moving_relabel (g : ℕ → LocalPerm) (y x : X) :
    (movingDivisor X n).pair (relabelEquiv X g y) (relabelEquiv X g x) =
      (movingDivisor X n).pair y x := by
  let Q := fun k => normalizedPair X (n k)
  have l := BusemannPairing.tendsto_pair Q (relabel_represents X g y.represents_out)
    (relabel_represents X g x.represents_out)
  refine tendsto_nhds_unique l
    ((BusemannPairing.tendsto_pair Q y.represents_out x.represents_out).congr fun k => ?_)
  have inner : ⟪g k • y.out k,g k • x.out k⟫ = ⟪y.out k,x.out k⟫ :=
    inner_group_smul ..
  dsimp only [Q,normalizedPair]
  split
  · simp only [FiltrationPairing.scale,one_smul]
    congr 1
    rw [X.pair_eq_of_subset subset_rfl,X.pair_eq_of_subset subset_rfl]
    simp only [GlobalLattices.pair,Filtration.pow_unit]
    refine Finset.sum_congr rfl fun v _ => congrArg (v.normalizedLogNorm * ·) ?_
    rw [← smul_comm (g k)]
    exact ((X.lattices v).pairing_action ((X.lattices v).isEquivariant (.ofLocalPerm (g k)))
      (y.out k) (divisor (n k : 𝓞 F) v • x.out k)).symm
  simp [BusemannPairing.ofPoint,inner]

end JetGeometry
