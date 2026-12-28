import CutSamples
import MeanScale

/-!
# Average the two opposite samples

The variance multiplier is common to all the coordinates.
Condition on the Gaussian sample to integrate it first.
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

include base onto in
theorem base_pair :
    Integrable (fun ω : Sites => pair(1,ω)) meas ∧
      (∫ ω : Sites, pair(1,ω) ∂meas) = 2 * (dg * sw(B)) := by
  obtain ⟨k,q⟩ := state_average B p d z g onto base
  have i : Integrable (fun ω => value(ω)) meas := k.integral_prod_right
  obtain ⟨l,v⟩ := add_reflection reflect_preserves i
  simp_rw [reflected_sample,one_smul]
  exact ⟨l,v.trans (congrArg (2*·) q)⟩

include mix onto in
theorem mixed_pair :
    Integrable both P ∧ (∫ ω : Sites, avg(ω) ∂meas) = 2 * (dg * sw(A)) := by
  let w := fun ω : Sites => value(ω)
  obtain ⟨k,q⟩ := state_average A p d z g onto mix
  have i : Integrable w ((P).map Frame.rescale) := k.integral_prod_right
  have l := i.comp_measurable Frame.rescale_measurable
  have eq : (∫ x, w (Frame.rescale x) ∂P) = dg * sw(A) := by
    rw [← integral_map Frame.rescale_measurable.aemeasurable i.aestronglyMeasurable]
    exact q
  obtain ⟨j,m⟩ := add_reflection ((MeasurePreserving.id μ).prod reflect_preserves) l
  have h : both = fun x : ℝ≥0 × Sites => w (Frame.rescale x) + w (Frame.rescale (x.1,-x.2)) := by
    funext x
    exact reflected_sample p d z x.2 s((x.1))
  have b : Integrable both P := by rw [h]; exact j
  refine ⟨b,?_⟩
  change (∫ ω, (∫ v, both (v,ω) ∂μ) ∂meas) = _
  rw [← integral_prod_symm _ b,h]
  exact m.trans (congrArg (2*·) eq)

end HeightGeometry.Cuts
