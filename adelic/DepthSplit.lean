import DepthCell

/-!
# Add one band while the reference stays fixed

Only the projection of the reference onto the new
band can contribute there. The contact of complementary
supports has a bound independent of the divisor.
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
local notation "E(" m "," S "," V ")" => (BusemannPairing.pair (FiltrationPairing.toBusemannPairing (X.pairing m)) (indicator S) (indicator V)
  - Real.log m * dim (S ⊓ V))
local notation "ref(" B ")" => (ofConst U (indicator B) : X)
local notation "test(" p "," t "," y "," B ")" =>
  (BusemannPairing.excess (FiltrationCone.divisorPairing X p) y ((t : ℝ≥0) • ref(B)))

theorem fixed_reference_error {B D A G : X.M.Sub Unit}
    (ha : IsDefinableFrom X.steps A) (hg : IsDefinableFrom X.steps G)
    (sep : IsCompl A G) (hd : D ≤ A) (split : B = D ⊔ B ⊓ G) :
    ∃ K : ℝ, ∀ (S T : X.M.Sub Unit), S ≤ A → T ≤ G → ∀ m : ℕ,
      |E(m,S ⊔ T,B) - (E(m,S,D) + E(m,T,B))| ≤ K := by
  obtain ⟨K,cap⟩ := divisor_ceiling (X := X.toAdelicModel) hg
  refine ⟨4 * (K - X.boxDeg 0 A),?_⟩
  intro S T hs ht m
  have upper := cap m A ha
  rw [sep.inf_eq_bot,dim_bot,mul_zero,sub_zero] at upper
  have sub : B ⊓ G ≤ G := inf_le_right
  have whole := divisor_excess_error (X := X.toAdelicModel) hs ht hd sub m
  have tail := divisor_excess_error (X := X.toAdelicModel) bot_le ht hd sub m
  rw [← split] at whole tail
  simp [dim_bot] at tail
  have lr := abs_le.mp whole
  have rl := abs_le.mp tail
  rw [abs_le]
  constructor <;> linarith only [lr.1,lr.2,rl.1,rl.2,upper]

theorem fixed_reference_split {B D A G : X.M.Sub Unit}
    (ha : IsDefinableFrom X.steps A) (hg : IsDefinableFrom X.steps G)
    (sep : IsCompl A G) (hd : D ≤ A) (split : B = D ⊔ B ⊓ G)
    {S T : ℕ → X.M.Sub Unit} (hs : ∀ k, S k ≤ A) (ht : ∀ k, T k ≤ G)
    {p : ℕ} (hp : 0 < p) (t : ℝ≥0) :
    test(p,t,pt(fun k => S k ⊔ T k),B) = test(p,t,pt(S),D) + test(p,t,pt(T),B) := by
  let m (k : ℕ) := p ^ ⌊t * (k.factorial:ℝ≥0)⌋₊
  have lim (Y : ℕ → X.M.Sub Unit) (V : X.M.Sub Unit) :
      Tendsto (fun k => E(m k,Y k,V) / H(k)) U (𝓝 test(p,t,pt(Y),V)) := by
    rw [public_power hp (rounded_factorial_ratio t)]
    simpa only [m,inner_indicator_indicator] using
      moving_limit X m (fun k => H(k)) (represents_indicators Y) (Represents.const (indicator V))
        (power_rate p (rounded_factorial_ratio t))
  obtain ⟨K,cap⟩ := fixed_reference_error (X := X) ha hg sep hd split
  have parts := (lim S D).add (lim T B)
  have small := tendsto_factorial_hyperfilter.const_div_atTop K
  have lo := parts.sub small
  have hi := parts.add small
  rw [sub_zero] at lo
  rw [add_zero] at hi
  refine tendsto_nhds_unique (lim (fun k => S k ⊔ T k) B)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_)
  all_goals
    filter_upwards with k
    simp only [← add_div,← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have abs := abs_le.mp (cap _ _ (hs k) (ht k) (m k))
    linarith only [abs.1,abs.2]

end JetGeometry
