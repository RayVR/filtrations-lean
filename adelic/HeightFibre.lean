import AdditionalCost

/-!
# Every height above the minimum with the same contact curves

The two references depend only on the cone. At the first reference
an admissible table has a realization of least height. Every larger
height occurs with exactly the same curves at all real depths.
At the second reference the integer samples certify the full height
of each of these realizations.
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

theorem samples_cost {x d : X} (free : HeightLE d 0) {b : ℝ} (upper : HeightLE x b)
    (sharp : ∀ c : ℝ, (∀ (s : Finset V) (n : ℕ), ∑ v ∈ s, contact v x d n ≤ c) → b ≤ c) :
    (∀ c, (∀ (s : Finset V) (n : ℕ), ∑ v ∈ s, contact v x d n ≤ c) ↔ b ≤ c) ∧
    ∀ c, HeightLE x c ↔ b ≤ c := by
  have cap (c : ℝ) (hc : HeightLE x c) (s : Finset V) (n : ℕ) :
      ∑ v ∈ s, contact v x d n ≤ c := by
    simpa using contact_budget s (fun _ => (n:ℝ≥0)) hc free
  exact ⟨fun c => ⟨sharp c,fun le s n => (cap b upper s n).trans le⟩,
    fun c => ⟨fun hc => sharp c (cap c hc),
      fun le Λ => (upper Λ).trans (add_le_add le le_rfl)⟩⟩

theorem table_minimum {ι : Type} {f : ι → ℕ → ℝ} {b : ℝ}
    (bd : ∀ (s : Finset ι) (n : ℕ), ∑ v ∈ s, f v n ≤ b) :
    ∃ u : ℝ, (∀ (s : Finset ι) (n : ℕ), ∑ v ∈ s, f v n ≤ u) ∧
      ∀ c : ℝ, (∀ (s : Finset ι) (n : ℕ), ∑ v ∈ s, f v n ≤ c) → u ≤ c := by
  let mass := fun j : Finset ι × ℕ => ∑ v ∈ j.1, f v j.2
  have bounded : BddAbove (Set.range mass) := by
    refine ⟨b,?_⟩
    rintro _ ⟨j,rfl⟩
    exact bd j.1 j.2
  let u := ⨆ j, mass j
  have bound (s : Finset ι) (n : ℕ) : ∑ v ∈ s, f v n ≤ u := le_ciSup bounded (s,n)
  have least (c : ℝ) (cap : ∀ (s : Finset ι) (n : ℕ), ∑ v ∈ s, f v n ≤ c) :
      u ≤ c := ciSup_le fun j => cap j.1 j.2
  exact ⟨u,bound,least⟩

theorem minimum_readout {f : V → ℕ → ℝ} {y d : X} {r : ℝ≥0} {u : ℝ}
    (least : ∀ c : ℝ, (∀ (s : Finset V) (n : ℕ), ∑ v ∈ s, f v n ≤ c) → u ≤ c)
    (free : HeightLE d 0) (hr : 0 < r) (hy : HeightLE y (u / (r:ℝ)))
    (read : ∀ v (n : ℕ), contact v (r • y) d n = f v n) :
    ∀ c, HeightLE (r • y) c ↔ u ≤ c := by
  have cost : HeightLE (r • y) u := by
    simpa only [mul_zero,mul_div_cancel₀ _ (NNReal.coe_pos.mpr hr).ne'] using hy.smul r
  exact (samples_cost free cost (fun c cap => least c (by simpa only [read] using cap))).2

variable (X) in
theorem profile_fibre :
    ∃ d e : X, HeightLE d 0 ∧ HeightLE e 0 ∧
    ∀ (f : V → ℕ → ℝ) (b : ℝ), (∀ v, f v 0 = 0) → (∀ v, Monotone (f v)) →
      (∀ v, Antitone (Δ_[1] (f v))) → (∀ (s : Finset V) (n : ℕ), ∑ v ∈ s, f v n ≤ b) →
    ∃ (u : ℝ) (y : X),
      (∀ c, (∀ (s : Finset V) (n : ℕ), ∑ v ∈ s, f v n ≤ c) ↔ u ≤ c) ∧
      (∀ c, HeightLE y c ↔ u ≤ c) ∧ (∀ v (n : ℕ), contact v y d n = f v n) ∧
    ∀ a, u ≤ a → ∃ z : X, (∀ v t, contact v z d t = contact v y d t) ∧
      (∀ c, (∀ (s : Finset V) (n : ℕ), ∑ v ∈ s, contact v z e n ≤ c) ↔ a ≤ c) ∧
      ∀ c, HeightLE z c ↔ a ≤ c := by
  obtain ⟨B,hb,E,G,A,C,D,he,hg,sep,inc,ha,hc,hd,h,g,sub,width,_,place⟩ :=
    samples_in_section X
  have free := indicator_zero_height (X := X) hb
  have enlarged := indicator_zero_height (X := X) (hd.sup hb)
  refine ⟨ref(B),ref(D ⊔ B),free,enlarged,?_⟩
  intro f b zero mono anti bd
  obtain ⟨u,bound,least⟩ := table_minimum bd
  obtain ⟨r,y,hr,⟨T,ht,lim⟩,hy,read⟩ := place f u zero mono anti bound
  have rp := NNReal.coe_pos.mpr hr
  have exactCost := minimum_readout least free hr hy read
  refine ⟨u,r • y,fun c => ⟨least c,fun le s n => (bound s n).trans le⟩,exactCost,read,?_⟩
  intro a le
  let v₀ : V := Classical.arbitrary _
  obtain ⟨S,hs,small,m,paid⟩ :=
    additional_cost (X := X) v₀ ha hc hd h g sub width (div_nonneg (sub_nonneg.mpr le) rp.le)
  let z := r • (pt(S) ⊔ y)
  have hz : HeightLE z a := by
    have total : HeightLE (pt(S) ⊔ y) ((a - u) / r + u / r) := by
      intro Λ
      simpa using lipschitzHeight_sup_le.trans (add_le_add (small Λ) (hy Λ))
    simpa only [mul_zero,← add_div,sub_add_cancel,mul_div_cancel₀ _ rp.ne'] using total.smul r
  refine ⟨z,?_,samples_cost enlarged hz ?_⟩
  · intro v t
    dsimp only [z]
    rw [contact_scale,contact_scale,unobserved_contact (X := X) he hg sep inc hs ht lim]
  have both (v : V) (n : ℕ) : contact v z ref(D ⊔ B) n =
      (r:ℝ) * contact v pt(S) ref(D) n + f v n := by
    dsimp only [z]
    rw [contact_scale,supported_contact (X := X) he hg sep inc (le_sup_right.trans sub) hs ht lim,
      mul_add,← read,contact_scale]
  intro c cap
  have base (v : V) (n : ℕ) : f v n ≤ contact v z ref(D ⊔ B) n := by
    rw [both]
    exact le_add_of_nonneg_left (mul_nonneg rp.le (contact_nonneg v _ _ _))
  have extra (n : ℕ) (up : m ≤ n) :
      f v₀ n + (a - u) ≤ contact v₀ z ref(D ⊔ B) n := by
    rw [both,add_comm]
    have big := contact_mono v₀ pt(S) ref(D) (Nat.cast_le.mpr up)
    rw [paid] at big
    exact add_le_add_left (by simpa only [mul_div_cancel₀ _ rp.ne'] using
      mul_le_mul_of_nonneg_left big rp.le) _
  simpa using table_lower zero mono least base v₀ m extra cap

end JetGeometry
