import PlaceCell

/-!
# A local test respects a split of the reference

The normalized error is bounded by contact between
the supports. This contact vanishes in the limit at
every depth because both supports have height zero.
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

theorem local_add_error {A G S T D W : X.M.Sub Unit}
    (sep : IsCompl A G) (hs : S ≤ A) (ht : T ≤ G)
    (hd : D ≤ A) (hw : W ≤ G) (n : ℕ) :
    |c(n,S ⊔ T,D ⊔ W) - (c(n,S,D) + c(n,T,W))| ≤ c(n,A,G) := by
  have cap (R Q : X.M.Sub Unit) : dim (R ⊔ Q) ≤ dim R + dim Q := by
    linarith only [val_sup_add_val_inf R Q,val_nonneg (R ⊓ Q)]
  have meet := intersection_error hs ht hd hw le_rfl le_rfl (cap S T) (cap D W)
  change |dim ((S ⊔ T) ⊓ (D ⊔ W)) - (dim (S ⊓ D) + dim (T ⊓ W))| ≤ dim (A ⊓ G) at meet
  rw [sep.inf_eq_bot,dim_bot,abs_nonpos_iff,sub_eq_zero] at meet
  have law := JetGeometry.contact_error L hs ht hd hw n
  dsimp only at law
  rw [sep.inf_eq_bot,dim_bot,mul_zero,sub_zero,meet,mul_add]
  refine le_trans (le_of_eq (congrArg abs ?_)) law
  ring

theorem local_add {A G D W : X.M.Sub Unit}
    (ha : IsDefinableFrom X.steps A) (hg : IsDefinableFrom X.steps G) (sep : IsCompl A G)
    {S T : ℕ → X.M.Sub Unit} (hs : ∀ k, S k ≤ A) (ht : ∀ k, T k ≤ G)
    (hd : D ≤ A) (hw : W ≤ G) (t : ℝ≥0) :
    contact v pt(fun k => S k ⊔ T k) ref(D ⊔ W) t =
      contact v pt(S) ref(D) t + contact v pt(T) ref(W) t := by
  have all := place_limit (X := X) v (fun k => S k ⊔ T k) (D ⊔ W) t
  have parts := (place_limit (X := X) v S D t).add (place_limit (X := X) v T W t)
  have err := place_limit (X := X) v (fun _ => A) G t
  have zero : v.pairing.excess ref(A) (t • ref(G)) = 0 := by
    have scaled : HeightLE (t • ref(G)) 0 := by
      simpa using (indicator_zero_height (X := X) hg).smul t
    rw [BusemannPairing.excess,one_mul,
      no_contact (indicator_zero_height (X := X) ha) scaled v,sub_self]
  have eq : v.pairing.excess pt(fun k => S k ⊔ T k) (t • ref(D ⊔ W)) =
      v.pairing.excess pt(S) (t • ref(D)) + v.pairing.excess pt(T) (t • ref(W)) := by
      refine tendsto_nhds_unique all ?_
      have lo := parts.sub err
      have hi := parts.add err
      change v.pairing.excess pt(fun _ => A) (t • ref(G)) = 0 at zero
      rw [zero,sub_zero] at lo
      rw [zero,add_zero] at hi
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
      all_goals
        filter_upwards with k
        simp only [← add_div,← sub_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have e := abs_le.mp (local_add_error (X := X) v sep (hs k) (ht k) hd hw e(t,k))
        linarith only [e.1,e.2]
  simp only [BusemannPairing.excess,one_mul] at eq
  rw [contact,contact,contact,eq,mul_add]

theorem place_split {A G B D : X.M.Sub Unit}
    (ha : IsDefinableFrom X.steps A) (hg : IsDefinableFrom X.steps G) (sep : IsCompl A G)
    {S T : ℕ → X.M.Sub Unit} (hs : ∀ k, S k ≤ A) (ht : ∀ k, T k ≤ G)
    (hd : D ≤ A) (split : B = D ⊔ B ⊓ G) (t : ℝ≥0) :
    contact v pt(fun k => S k ⊔ T k) ref(B) t =
      contact v pt(S) ref(D) t + contact v pt(T) ref(B) t := by
  have hw : B ⊓ G ≤ G := inf_le_right
  have all := local_add (X := X) v ha hg sep hs ht hd hw t
  have rest := local_add (X := X) v ha hg sep (S := fun _ => ⊥) (fun _ => bot_le) ht hd hw t
  rw [← split] at all rest
  have zero : pt(fun _ => (⊥ : X.M.Sub Unit)) = 0 := by
    refine (represents_indicators _).unique Represents.zero fun k => ?_
    ext r
    rw [step_zero,step_indicator]
    split_ifs <;> rfl
  have vanish : contact v (0 : X) ref(D) t = 0 := by simp [contact]
  simp only [bot_sup_eq,zero,vanish,zero_add] at rest
  rw [all,← rest]

end JetGeometry
