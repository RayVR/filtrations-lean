import CodeComparison
import MaxTransfer
import ScaleError

/-!
# Expected maxima control every system of equations in one frame

The comparison is uniform in the number field, the matrix,
the positions of the columns, the shifts and the modulus.
-/

noncomputable section
open Finset MeasureTheory
namespace HeightGeometry.Cuts
variable {I : Type} [DecidableEq I] {c : Finset I → ℝ}
  (null : c ∅ = 0)
  (sub : ∀ a b, c (a ∪ b) + c (a ∩ b) ≤ c a + c b)
  (x y : I → ℝ)
local notation "up(" S "," x "," t ")" => (Finset.filter (fun i => t < x i) S)

variable [Fintype I] (zero : c univ = 0)
open Bases
local notation "lev(" c "," x ")" => (fun t : ℝ => c up(univ,x,t))
local notation "price(" c "," x ")" => (∫ t : ℝ, c up(univ,x,t))
local notation "at₀(" w "," x ")" => (fun t : ℝ => ∑ i : I, w i * jump (x i) t)
local notation "form(" w "," x ")" => (∑ i : I, w i * x i)

variable (sym : ∀ a, c aᶜ = c a)
local notation "sum₀(" x "," y "," s ")" => (fun i => x i + (s:ℝ) * y i)
local notation "g(" c "," x "," y "," s ")" =>
  (price(c,sum₀(x,y,s)) + price(c,sum₀(x,y,(-s))))


include null sub zero sym in
theorem paired_lines (u : ℝ) (hu : 0 ≤ u) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ g(c,x,y,u) = a + u*b ∧
      ∀ t, 0 ≤ t → a + t*b ≤ g(c,x,y,t) := by
  obtain ⟨a,b,e,l,_⟩ := pair_support null sub x y zero sym u
  have bound (t : ℝ) (ht : 0 ≤ t) : |a| + t*|b| ≤ g(c,x,y,t) := by
    have m := l (-t)
    rw [neg_neg,add_comm (price(c,sum₀(x,y,(-t))))] at m
    rw [← show |t*b| = t*|b| by rw [abs_mul,abs_of_nonneg ht]]
    rcases abs_le.mp (l t) with ⟨x₁,y₁⟩
    rcases abs_le.mp m with ⟨z,w⟩
    simp only [abs_eq_max_neg,max_def]
    split_ifs <;> linarith only [x₁,y₁,z,w]
  refine ⟨|a|,|b|,abs_nonneg _,abs_nonneg _,le_antisymm ?_ (bound u hu),bound⟩
  rw [e]
  exact add_le_add (le_abs_self a) (mul_le_mul_of_nonneg_left (le_abs_self b) hu)

end HeightGeometry.Cuts

noncomputable section
open NumberField Matrix MeasureTheory Finset Discrete Gaussian
open scoped NNReal
namespace HeightGeometry.Cuts
open Tower
variable {F : Type} [Field F] [NumberField F] {I J : Type} [Fintype I] [Fintype J]
  (p : Matrix I J (𝓞 F)) (d : ℕ+)
local notation "R" => (𝓞 F ⧸ Ideal.span ({(d:𝓞 F)} : Set (𝓞 F)))
local notation "hom₀" => (Ideal.Quotient.mk (Ideal.span ({(d:𝓞 F)} : Set (𝓞 F))))
local notation "bill₀(" S ")" => (stateLog p d (S : Set J) (S : Set J)ᶜ)
local notation "cost₀" => (fun a : Finset J => bill₀(a))

open ProbabilityTheory Filter
local notation "Sites" => (Site → ℝ)
local notation "V" => ((Site →₀ ℝ) × ℝ)
variable (z : J → V) (g : LocalPerm)
local notation "dg" => ((Module.finrank ℚ F):ℝ)
local notation "value(" ω ")" => (∫ t, stateCost p d z ω t)
local notation "offset" => (fun j => Prod.snd (z j))
local notation "noise(" ω ")" => (fun j => Finsupp.linearCombination ℝ ω (Prod.fst (z j)))
local notation "up(" S "," x "," t ")" => (Finset.filter (fun i => t < x i) S)
local notation "price(" c "," x ")" => (∫ t : ℝ, c up(univ,x,t))
local notation "sum₀(" x "," y "," s ")" => (fun i => x i + (s:ℝ) * y i)
local notation "g(" c "," x "," y "," s ")" =>
  (price(c,sum₀(x,y,s)) + price(c,sum₀(x,y,(-s))))
local notation "pair(" s "," ω ")" => g(cost₀,offset,noise(ω),s)
local notation "meas" => SiteLaw.law
variable (A B : AdelicModel F) (onto : Function.Surjective p.mulVec)
local notation "sw(" A ")" => (arithmeticSweep A p d (fun _ => g) z)

open scoped NNReal
variable (ρ : ProbabilityMeasure ℝ≥0)
local notation "μ" => (ρ : Measure ℝ≥0)
local notation "s(" v ")" => (Real.sqrt ((v:ℝ≥0):ℝ))
local notation "r" => (∫ v : ℝ≥0, s(v) ∂ρ)
local notation "e₀" => (∫ v : ℝ≥0, max 1 s(v) ∂ρ)

local notation "P" => (Measure.prod μ meas)
local notation "both" => (fun w : ℝ≥0 × Sites => pair(s((Prod.fst w)),(Prod.snd w)))
local notation "avg(" ω ")" => (∫ v : ℝ≥0, pair(s(v),ω) ∂ρ)
variable (mix : FrameLaw A (Frame.rescaled ρ)) (base : FrameLaw B SiteLaw.law)

variable (σ : ProbabilityMeasure ℝ≥0) (mix' : FrameLaw B (Frame.rescaled σ))
  {C : ℝ} (hc : 1 ≤ C)
  (ub : ∀ t : ℝ, 0 ≤ t → (∫ v : ℝ≥0, max t (Real.sqrt (v:ℝ)) ∂ρ) ≤
      C * ∫ v : ℝ≥0, max t (Real.sqrt (v:ℝ)) ∂σ)
local notation "avg₁(" ω ")" => (∫ v : ℝ≥0, pair(s(v),ω) ∂σ)
local notation "max₀(" ρ "," t ")" =>
  (∫ v : ℝ≥0, max t s(v) ∂(ρ : ProbabilityMeasure ℝ≥0))

include mix mix' onto ub hc in
theorem max_code : sw(A) ≤ C * sw(B) := by
  classical
  obtain ⟨ma,ea⟩ := mixed_pair p d z g A onto ρ mix
  obtain ⟨mb,eb⟩ := mixed_pair p d z g B onto σ mix'
  obtain ⟨α,ia,xa,ha⟩ := Frame.frame_exists A
  obtain ⟨β,ib,xb,hb⟩ := Frame.frame_exists B
  obtain rfl := Frame.variance_unique A mix ha
  obtain rfl := Frame.variance_unique B mix' hb
  have m : ∀ᵐ ω : Sites ∂meas, avg(ω) ≤ C * avg₁(ω) := by
    filter_upwards [ma.prod_left_ae,mb.prod_left_ae] with ω ua ub'
    exact max_transfer (G := fun s => pair(s,ω))
      (paired_lines (log_cut_zero p d) (log_cut_submodular p d) offset noise(ω)
        (by simpa only [Finset.compl_empty] using!
          (log_cut_sym p d (∅ : Finset J)).trans (log_cut_zero p d))
        (log_cut_sym p d))
      (root_integrable ia) (root_integrable ib) ub xa xb hc ua ub'
  have j : Integrable (fun ω : Sites => avg(ω)) meas := ma.integral_prod_right
  have k : Integrable (fun ω : Sites => avg₁(ω)) meas := mb.integral_prod_right
  have r₁ := integral_mono_ae j (k.const_mul C) m
  rw [integral_const_mul,ea,eb] at r₁
  apply le_of_mul_le_mul_left _ (show 0 < 2*dg from mul_pos zero_lt_two (Nat.cast_pos.mpr Module.finrank_pos))
  linarith only [r₁]

end HeightGeometry.Cuts
