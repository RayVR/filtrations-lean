import PlaceFamily
import PrimeReadout

/-!
# The exact range of all local profiles

Fix one reference of height zero. For each finite place
prescribe a sequence of contacts in product formula units.
One common budget and the separate concavity conditions
are necessary and sufficient. The reference is independent
of the profiles and the budget.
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

open HeightGeometry
open scoped fwdDiff
local notation "V" => (HeightOneSpectrum (𝓞 F))
open MetricLattice RealFiltration RankModule
local notation "ref(" B ")" => (ofConst U (indicator B) : X)
local notation "pt(" G ")" => (ofFamily U (fun k => indicator (G k)) : X)

theorem place_conditions {f : V → ℕ → ℝ} {b : ℝ} {y d : X}
    (hd : HeightLE d 0) (hy : HeightLE y b)
    (same : ∀ v (n : ℕ), contact v y d n = f v n) :
    (∀ v, f v 0 = 0) ∧ (∀ v, Monotone (f v)) ∧ (∀ v, Antitone (Δ_[1] (f v))) ∧
      ∀ (s : Finset V) (n : ℕ), ∑ v ∈ s, f v n ≤ b := by
  have samples (v : V) (n : ℕ) :
      f v n = v.normalizedLogNorm * profile v.pairing y d n := by
    rw [← same,profile,contact,BusemannPairing.excess,one_mul]
  have diff (v : V) (n : ℕ) :
      Δ_[1] (f v) n = v.normalizedLogNorm * Δ_[1] (profile v.pairing y d) n := by
    rw [fwdDiff,samples,samples,fwdDiff,mul_sub]
  refine ⟨fun v => by rw [samples,profile_zero,mul_zero],?_,?_,?_⟩
  · intro v n m le
    rw [samples,samples]
    exact mul_le_mul_of_nonneg_left (profile_monotone _ _ _ le) v.normalizedLogNorm_pos.le
  · intro v n m le
    rw [diff,diff]
    exact mul_le_mul_of_nonneg_left (increments_antitone v y d NNReal.factorial_pos le)
      v.normalizedLogNorm_pos.le
  intro s n
  simpa only [same,mul_zero,Real.sqrt_zero,add_zero] using
    contact_budget s (fun _ => (n:ℝ≥0)) hy hd

theorem place_weight_lower (v : V) :
    Real.log 2 / Module.finrank ℚ F ≤ v.normalizedLogNorm := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have big := NumberField.HeightOneSpectrum.one_lt_absNorm v
  exact Real.log_le_log (by norm_num)
    (show (2:ℝ) ≤ Ideal.absNorm v.asIdeal by exact_mod_cast big)

theorem contact_scale (v : V) (r : ℝ≥0) (y d : X) (t : ℝ≥0) :
    contact v (r • y) d t = (r:ℝ) * contact v y d t := by
  rw [contact,contact,BusemannPairing.smul_left,CatZeroCone.inner_smul_left]
  ring

variable (X) in
theorem samples_in_section :
    ∃ B : X.M.Sub Unit, IsDefinableFrom X.steps B ∧
    ∃ E₀ G₀ A₀ C₀ D₀ : X.M.Sub Unit,
      IsDefinableFrom X.steps E₀ ∧ IsDefinableFrom X.steps G₀ ∧ IsCompl E₀ G₀ ∧
      B ≤ G₀ ∧ IsDefinableFrom X.steps A₀ ∧ IsDefinableFrom X.steps C₀ ∧
      IsDefinableFrom X.steps D₀ ∧ IsCompl A₀ D₀ ∧ IsCompl A₀ C₀ ∧ C₀ ⊔ D₀ ≤ E₀ ∧
      0 < dim C₀ - dim (C₀ ⊓ D₀) ∧ (∃ Z : X.M.Sub Unit, IsCompl Z B) ∧
    ∀ (f : V → ℕ → ℝ) (b : ℝ), (∀ v, f v 0 = 0) → (∀ v, Monotone (f v)) →
      (∀ v, Antitone (Δ_[1] (f v))) → (∀ (s : Finset V) (n : ℕ), ∑ v ∈ s, f v n ≤ b) →
    ∃ (r : ℝ≥0) (y : X), 0 < r ∧ (∃ T : ℕ → ℕ → X.M.Sub Unit, (∀ n k, T n k ≤ G₀) ∧
        Tendsto (fun n => pt(T n)) atTop (𝓝 y)) ∧
      HeightLE y (b / (r:ℝ)) ∧ ∀ v (n : ℕ), contact v (r • y) ref(B) n = f v n := by
  obtain ⟨ε,B,pos,hb,E₀,G₀,A₀,C₀,D₀,hE,hG,sep,inc,hA,hC,hD,h,g,sub,width,dual,place⟩ :=
    place_family X
  refine ⟨B,hb,E₀,G₀,A₀,C₀,D₀,hE,hG,sep,inc,hA,hC,hD,h,g,sub,width,dual,?_⟩
  intro f b zero mono anti bd
  have positive : 0 < Real.log 2 / Module.finrank ℚ F :=
    div_pos (Real.log_pos (by norm_num)) (by exact_mod_cast Module.finrank_pos)
  refine prime_readout (X := X) (ν := fun v : V => v.normalizedLogNorm)
    zero mono anti bd pos positive place_weight_lower
    (fun y => ∃ T : ℕ → ℕ → X.M.Sub Unit, (∀ n k, T n k ≤ G₀) ∧
        Tendsto (fun n => pt(T n)) atTop (𝓝 y))
    (fun v y n => contact v y ref(B) n) (fun v r y n => contact_scale v r y ref(B) n) ?_
  intro w hw fit p a
  obtain ⟨y,z,x,mem,read,off,upper,lim⟩ := place w hw fit p a
  exact ⟨y,fun q j n => contact q (z j) (x j) n,mem,fun j n => read j n,
    fun j q ne n => off j q ne n,upper,fun q n => lim q n⟩

variable (X) in
theorem place_samples :
    ∃ d : X, HeightLE d 0 ∧ ∀ (f : V → ℕ → ℝ) (b : ℝ),
      (∃ y : X, HeightLE y b ∧ ∀ v (n : ℕ), contact v y d n = f v n) ↔
      (∀ v, f v 0 = 0) ∧ (∀ v, Monotone (f v)) ∧ (∀ v, Antitone (Δ_[1] (f v))) ∧
      ∀ (s : Finset V) (n : ℕ), ∑ v ∈ s, f v n ≤ b := by
  obtain ⟨B,hb,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,place⟩ := samples_in_section X
  have free := indicator_zero_height (X := X) hb
  refine ⟨ref(B),free,?_⟩
  intro f b
  constructor
  · rintro ⟨y,hy,same⟩
    exact place_conditions free hy same
  rintro ⟨zero,mono,anti,bd⟩
  obtain ⟨r,y,hr,_,hy,read⟩ := place f b zero mono anti bd
  refine ⟨r • y,?_,read⟩
  simpa only [mul_zero,mul_div_cancel₀ _ (NNReal.coe_pos.mpr hr).ne'] using hy.smul r

end JetGeometry
