import AtomicDepths
import DivisorSamples
import SampleWidths

/-!
# The possible integer samples and their least height

A single zero-height reference works for all rational
integers greater than one. A bounded sequence is attainable
at cost at most b exactly when it starts at zero, has
decreasing nonnegative increments and stays below b.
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

open scoped fwdDiff
local notation "resp(" p "," y "," d "," t ")" =>
  (BusemannPairing.excess (FiltrationCone.divisorPairing X p) y ((t : ℝ≥0) • d))

theorem excess_scale {ν : ℝ} (P : BusemannPairing X ν) (r : ℝ≥0) (y x : X) :
    P.excess (r • y) x = r * P.excess y x := by
  rw [BusemannPairing.excess,BusemannPairing.smul_left,
    CatZeroCone.inner_smul_left,BusemannPairing.excess]
  ring

variable (X) in
theorem optimal_samples :
    ∃ d : X, HeightLE d 0 ∧ ∀ p : ℕ, 1 < p → ∀ f : ℕ → ℝ,
      (f 0 = 0 ∧ Monotone f ∧ Antitone (Δ_[1] f) ∧ Tendsto (Δ_[1] f) atTop (𝓝 0)) ↔
      ∃ y : X, y ∈ closure {z : X | ∃ b, HeightLE z b} ∧
        (∀ n : ℕ, resp(p,y,d,n) = f n) ∧
        ∀ b : ℝ, HeightLE y b ↔ ∀ n, f n ≤ b := by
  obtain ⟨ε,d,pos,free,place⟩ := atomic_depths X
  refine ⟨d,free,?_⟩
  intro p hp f
  constructor
  · rintro ⟨zero,mono,anti,lim⟩
    have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
    obtain ⟨r,w,hr,hw,bd,values⟩ := sample_widths zero mono anti lim pos hl
    obtain ⟨y,mem,meas,_,exact'⟩ := place w hw bd p (by omega) (fun i => (i+1:ℕ))
    have eq (n : ℕ) : (r : ℝ) * resp(p,y,d,n) = f n :=
      tendsto_nhds_unique ((meas n).const_mul (r:ℝ)) (values n)
    have same (n : ℕ) : resp(p,r • y,d,n) = f n :=
      (excess_scale _ r y _).trans (eq n)
    refine ⟨r • y,height_smul mem r,same,?_⟩
    intro b
    constructor
    · intro hy n
      exact (same n).symm.trans_le (reference_bound hy free p n)
    intro cap
    have rpos : 0 < (r:ℝ) := NNReal.coe_pos.mpr hr
    have small : HeightLE y (b / (r:ℝ)) :=
      (exact' _).mpr fun n => (le_div_iff₀ rpos).mpr (by rw [mul_comm,eq]; exact cap n)
    simpa only [mul_zero,mul_div_cancel₀ _ rpos.ne'] using small.smul r
  rintro ⟨y,mem,same,_⟩
  have cond := sample_conditions mem (subset_closure ⟨0,free⟩) (p : 𝓞 F)
  rw [← funext same]
  exact cond

variable (X) in
theorem bounded_samples :
    ∃ d : X, HeightLE d 0 ∧ ∀ p : ℕ, 1 < p → ∀ (f : ℕ → ℝ) (b : ℝ),
      (∃ y : X, HeightLE y b ∧ ∀ n : ℕ, resp(p,y,d,n) = f n) ↔
      f 0 = 0 ∧ Monotone f ∧ Antitone (Δ_[1] f) ∧ ∀ n, f n ≤ b := by
  obtain ⟨d,hd,law⟩ := optimal_samples X
  refine ⟨d,hd,?_⟩
  intro p hp f b
  constructor
  · rintro ⟨y,hy,same⟩
    have cond := sample_conditions (y := y) (d := d)
      (subset_closure ⟨b,hy⟩) (subset_closure ⟨0,hd⟩) (p : 𝓞 F)
    rw [← funext same]
    exact ⟨cond.1,cond.2.1,cond.2.2.1,fun n => reference_bound hy hd p n⟩
  rintro ⟨zero,pos,anti,bd⟩
  have lim := Depth.limit pos anti
  rw [Depth.residual_zero zero pos ⟨b,Set.forall_mem_range.mpr bd⟩] at lim
  obtain ⟨y,_,eq,upper⟩ := (law p hp f).mp ⟨zero,pos,anti,lim⟩
  exact ⟨y,(upper b).mpr bd,eq⟩

end JetGeometry
