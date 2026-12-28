import PlaceSamples

/-!
# A second reference on a complementary support

Only the larger reference sees the added component.
This identity holds at every real depth. The other
component may be a limit of indicators.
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
open scoped fwdDiff

theorem contact_limit {y : X} {z : ℕ → X} (lim : Tendsto z atTop (𝓝 y))
    (v : V) (d : X) (t : ℝ≥0) :
    Tendsto (fun n => contact v (z n) d t) atTop (𝓝 (contact v y d t)) := by
  simpa only [contact,BusemannPairing.excess,one_mul] using
    (excess_limit v.pairing lim (t • d)).const_mul v.normalizedLogNorm

theorem indicator_join (S T : ℕ → X.M.Sub Unit) :
    pt(S) ⊔ pt(T) = pt(fun k => S k ⊔ T k) := by
  refine ((represents_indicators S).sup (represents_indicators T)).unique
    (represents_indicators _) fun k => ?_
  apply RealFiltration.ext
  intro r
  simp only [step_sup,step_indicator]
  split_ifs <;> simp

theorem supported_contact {E G B D : X.M.Sub Unit}
    (he : IsDefinableFrom X.steps E) (hg : IsDefinableFrom X.steps G)
    (sep : IsCompl E G) (hb : B ≤ G) (hd : D ≤ E)
    {S : ℕ → X.M.Sub Unit} (hs : ∀ k, S k ≤ E)
    {T : ℕ → ℕ → X.M.Sub Unit} (ht : ∀ n k, T n k ≤ G)
    {y : X} (lim : Tendsto (fun n => pt(T n)) atTop (𝓝 y)) (v : V) (t : ℝ≥0) :
    contact v (pt(S) ⊔ y) ref(D ⊔ B) t =
      contact v pt(S) ref(D) t + contact v y ref(B) t := by
  have both := (tendsto_const_nhds (x := pt(S))).sup_nhds lim
  have gain := (contact_limit lim v ref(B) t).const_add (contact v pt(S) ref(D) t)
  refine tendsto_nhds_unique (contact_limit both v ref(D ⊔ B) t) (gain.congr fun n => ?_)
  rw [indicator_join (X := X)]
  exact (local_add (X := X) v he hg sep hs (ht n) hd hb t).symm

theorem unobserved_contact {E G B : X.M.Sub Unit}
    (he : IsDefinableFrom X.steps E) (hg : IsDefinableFrom X.steps G)
    (sep : IsCompl E G) (hb : B ≤ G)
    {S : ℕ → X.M.Sub Unit} (hs : ∀ k, S k ≤ E)
    {T : ℕ → ℕ → X.M.Sub Unit} (ht : ∀ n k, T n k ≤ G)
    {y : X} (lim : Tendsto (fun n => pt(T n)) atTop (𝓝 y)) (v : V) (t : ℝ≥0) :
    contact v (pt(S) ⊔ y) ref(B) t = contact v y ref(B) t := by
  have law := supported_contact (X := X) he hg sep hb bot_le hs ht lim v t
  have zero : ref(⊥) = 0 := by
    refine (Represents.const _).unique Represents.zero fun k => ?_
    ext r
    rw [step_zero,step_indicator]
    split_ifs <;> rfl
  have no : contact v pt(S) (0 : X) t = 0 := by simp [contact,BusemannPairing.zero_right]
  rw [bot_sup_eq,zero,no,zero_add] at law
  exact law

end JetGeometry
