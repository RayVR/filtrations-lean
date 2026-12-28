import HeightFibre

/-!
# The height of a sum on two complementary subspaces

Submodularity gives the reverse of the usual upper bound.
Intersect the sum with the first subspace. Then intersect
the enlarged sum with the second subspace to recover
the other component. Both subspaces must have height zero.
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

theorem split_height_budget {x y e g : X}
    (he : HeightLE e 0) (hg : HeightLE g 0)
    (first : (x ⊔ y) ⊓ e = x) (second : ((x ⊔ y) ⊔ e) ⊓ g = y) (c : ℝ) :
    HeightLE (x ⊔ y) c ↔ ∃ a b, HeightLE x a ∧ HeightLE y b ∧ a + b ≤ c := by
  constructor
  · intro h
    obtain ⟨a,b,hx,hs,le⟩ := HeightGeometry.exchange (G := 0) (T := 0) inferInstance h he
    rw [first] at hx
    refine ⟨a,b,hx,?_,by simpa [submodularGap] using le⟩
    rw [← second]
    intro Λ
    simpa using lipschitzHeight_inf_le.trans (add_le_add (hs Λ) (hg Λ))
  rintro ⟨a,b,hx,hy,le⟩ Λ
  have bound := lipschitzHeight_sup_le.trans (add_le_add (hx Λ) (hy Λ))
  simpa using bound.trans (by simpa using le : _ ≤ c + (Λ:ℝ) * 0)

theorem indicator_meet (S T : ℕ → X.M.Sub Unit) :
    pt(S) ⊓ pt(T) = pt(fun k => S k ⊓ T k) := by
  refine ((represents_indicators S).inf (represents_indicators T)).unique
    (represents_indicators _) fun k => ?_
  apply RealFiltration.ext
  intro r
  simp only [step_inf,step_indicator]
  split_ifs <;> simp

theorem indicator_parts {E G : X.M.Sub Unit} (sep : IsCompl E G)
    {S T : ℕ → X.M.Sub Unit} (hs : ∀ k, S k ≤ E) (ht : ∀ k, T k ≤ G) :
    (pt(S) ⊔ pt(T)) ⊓ ref(E) = pt(S) ∧ ((pt(S) ⊔ pt(T)) ⊔ ref(E)) ⊓ ref(G) = pt(T) := by
  have aux (k : ℕ) : (S k ⊔ T k) ⊓ E = S k := by
    rw [sup_inf_assoc_of_le _ (hs k),(sep.symm.disjoint.mono_left (ht k)).eq_bot,sup_bot_eq]
  have aux' (k : ℕ) : ((S k ⊔ T k) ⊔ E) ⊓ G = T k := by
    rw [sup_comm (S k),sup_assoc,sup_eq_right.mpr (hs k),
      sup_inf_assoc_of_le _ (ht k),sep.inf_eq_bot,sup_bot_eq]
  change (pt(S) ⊔ pt(T)) ⊓ pt(fun _ => E) = pt(S) ∧
    ((pt(S) ⊔ pt(T)) ⊔ pt(fun _ => E)) ⊓ pt(fun _ => G) = pt(T)
  simp only [indicator_join,indicator_meet,aux,aux',and_self]

theorem complementary_parts {E G : X.M.Sub Unit} (sep : IsCompl E G)
    {S : ℕ → X.M.Sub Unit} (hs : ∀ k, S k ≤ E)
    {T : ℕ → ℕ → X.M.Sub Unit} (ht : ∀ n k, T n k ≤ G)
    {y : X} (lim : Tendsto (fun n => pt(T n)) atTop (𝓝 y)) :
    (pt(S) ⊔ y) ⊓ ref(E) = pt(S) ∧ ((pt(S) ⊔ y) ⊔ ref(E)) ⊓ ref(G) = y := by
  have union := (tendsto_const_nhds (x := pt(S))).sup_nhds lim
  have fst := union.inf_nhds (tendsto_const_nhds (x := ref(E)))
  have snd := (union.sup_nhds (tendsto_const_nhds (x := ref(E)))).inf_nhds
    (tendsto_const_nhds (x := ref(G)))
  have law (n : ℕ) := indicator_parts (X := X) sep hs (ht n)
  exact ⟨tendsto_nhds_unique (fst.congr fun n => (law n).1) tendsto_const_nhds,
    tendsto_nhds_unique (snd.congr fun n => (law n).2) lim⟩

theorem complementary_height {E G : X.M.Sub Unit}
    (he : IsDefinableFrom X.steps E) (hg : IsDefinableFrom X.steps G) (sep : IsCompl E G)
    {S : ℕ → X.M.Sub Unit} (hs : ∀ k, S k ≤ E)
    {T : ℕ → ℕ → X.M.Sub Unit} (ht : ∀ n k, T n k ≤ G)
    {y : X} (lim : Tendsto (fun n => pt(T n)) atTop (𝓝 y))
    {a b : ℝ} (ha : ∀ c, HeightLE pt(S) c ↔ a ≤ c) (hb : ∀ c, HeightLE y c ↔ b ≤ c)
    (c : ℝ) : HeightLE (pt(S) ⊔ y) c ↔ a + b ≤ c := by
  obtain ⟨one,two⟩ := complementary_parts (X := X) sep hs ht lim
  rw [split_height_budget (indicator_zero_height he) (indicator_zero_height hg) one two]
  constructor
  · rintro ⟨u,v,hu,hv,le⟩
    exact (add_le_add ((ha u).mp hu) ((hb v).mp hv)).trans le
  exact fun le => ⟨a,b,(ha a).mpr le_rfl,(hb b).mpr le_rfl,le⟩

end JetGeometry
