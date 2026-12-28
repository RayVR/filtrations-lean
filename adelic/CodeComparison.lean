import ReflectedStates

/-!
# Uniform comparison of common-frame sweeps

All systems, moduli and real shifts use the same two constants.
The lower constant is the mean scale. The upper constant is
the mean of the maximum of the scale and one.
-/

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

include mix base onto in
theorem compare_codes : r * sw(B) ≤ sw(A) ∧ sw(A) ≤ e₀ * sw(B) := by
  classical
  obtain ⟨m,eq⟩ := mixed_pair p d z g A onto ρ mix
  obtain ⟨i,b⟩ := base_pair p d z g B onto base
  have j : Integrable (fun ω : Sites => avg(ω)) meas := m.integral_prod_right
  have l := (mean_scale A ρ mix).2.1
  have root : Integrable (fun v : ℝ≥0 => s(v)) μ := by
    obtain ⟨σ,k,_,h⟩ := Frame.frame_exists A
    obtain rfl := Frame.variance_unique A mix h
    exact root_integrable k
  have zero : cost₀ univ = 0 := by
    simpa only [Finset.compl_empty,log_cut_zero] using
      (log_cut_sym p d (∅ : Finset J)).trans (log_cut_zero p d)
  have bounds : ∀ᵐ ω : Sites ∂meas,
      r * pair(1,ω) ≤ avg(ω) ∧ avg(ω) ≤ e₀ * pair(1,ω) := by
    filter_upwards [m.prod_left_ae] with ω h
    exact compare_pair (log_cut_zero p d) (log_cut_submodular p d)
      offset noise(ω) zero (log_cut_sym p d) ρ root l h
  have pos : 0 < 2*dg := mul_pos zero_lt_two (Nat.cast_pos.mpr Module.finrank_pos)
  have low := integral_mono_ae (i.const_mul r) j (bounds.mono fun _ h => h.1)
  have high := integral_mono_ae j (i.const_mul e₀) (bounds.mono fun _ h => h.2)
  rw [integral_const_mul,b,eq] at low high
  constructor
  · apply le_of_mul_le_mul_left _ pos
    linarith only [low]
  apply le_of_mul_le_mul_left _ pos
  linarith only [high]

end HeightGeometry.Cuts
