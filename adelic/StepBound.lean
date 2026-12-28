import InputAverage

/-!
# The Hadamard bound for a mixture with an atom at zero

The reduced bound applies to every product of generating steps.
The depth of the congruence may vary from row to row.
-/

noncomputable section
open NumberField IsDedekindDomain ValuedModule RankModule Matrix Filter Topology
  Discrete Discrete.PartitionProfile Gaussian MeasureTheory ProbabilityTheory
open scoped NNReal House
namespace HeightGeometry.Scales
open Gaussian.ConvexLogVolume PlaceModule MetricLattice ValuedLattice
variable {I J K : Type} [Field K] [NumberField K] [Fintype I] [Fintype J]
  (F : LocalLogVolumeFamily K) (p : Matrix I J (𝓞 K)) (s : J → Label) (t : I → Label)
  (D : Finset (HeightOneSpectrum (𝓞 K)))
local notation "Cl" => (𝓞 (AlgebraicClosure K))
local notation "K₀(" p ")" => (Matrix.mapAlgebraMap K p)
local notation "L₀(" p ")" => (Matrix.mapAlgebraMap Cl p)
local notation "main(" F ")" => (GaussianLogVolume.toConvexLogVolume
  (LocalLogVolumeFamily.toGaussianLogVolume F))
local notation "loc(" F "," w ")" => (LocalLogVolumeFamily.Δ F w)
local notation "wt(" w ")" => (HeightOneSpectrum.normalizedLogNorm w)
local notation "box₀(" H "," s ")" => (Sub.box (ConvexLogVolume.lattice H ∘ s))
local notation "cap(" H "," s ")" => (PlaceModule.ball (ConvexLogVolume.placeModule H) 0 J ⊓ box₀(H,s))
local notation "cost(" H "," p "," s "," t ")" =>
  (Sub.conditions cap(H,s) p box₀(H,t))
local notation "post(" H "," p "," s ")" =>
  (LogVolume.vol (ConvexLogVolume.toLogVolume H) (Matrix.bordered p) (Sum.elim 0 s) -
    ∑ j, Prod.snd (s j))
local notation "both(" p ")" => (Matrix.fromRows 1 p)
local notation "scalar(" s ")" => (fun j : J => ((0,min (0:ℝ) (Prod.snd (s j))) : Label))
local notation "debt(" F "," s "," t ")" =>
  (∑ w ∈ D, wt(w) * (cost(main(F),K₀(p),s,t) - cost(loc(F,w),L₀(p),s,t)))
local notation "extra" => ((Fintype.card J : ℝ) * Real.log 2)
local notation "charge" => (Matrix.hadamardSize p)

variable {ρ : ProbabilityMeasure ℝ≥0}
  (small : ∀ᵐ v ∂(ρ : Measure ℝ≥0), v ≤ 1)
  {L : (ℝ≥0 → ℝ) →ₗ[ℝ] ℝ}
  (avg : ∀ f : ℝ≥0 → ℝ, Integrable f ρ → L f = ∫ v, f v ∂ρ)
  {μ : (RankFamily K → ℝ) →ₗ[ℝ] ℝ} (h : Slopes.Admissible μ)
  (lower : Real.exp (-5) ≤ ∫ v, gap v ∂ρ)
local notation "base" => (Slopes.family h)
local notation "mix" => (integrated small avg h lower)
local notation "atom" => (Measure.real (ρ : Measure ℝ≥0) {0})
local notation "rate" => ((1-atom)*Real.log 2)
local notation "bill(" v ")" => debt(base,(path s v),(path t v))

local notation "capD(" d ")" => (fun i : I => ((0,-((d i : ℕ):ℝ)) : Label))
local notation "levels(" H "," s ")" =>
  (Sub.box (fun j => ConvexLogVolume.step H (s j)))
local notation "cols(" H "," s "," n ")" => (Subtype.val levels(H,s) n)
local notation "total(" F "," s "," n "," d ")" =>
  (LocalLogVolumeFamily.countDefect F D cols(main(F),s,n) (fun w => cols(loc(F,w),s,n)) p d)

variable {n : ℕ} {d : I → ℕ} (le : ∀ j, d j ≤ n)

include le in
theorem price_limit :
    Tendsto (fun c : ℝ≥0 => debt(F,(c • s),capD(d))) atTop (𝓝 total(F,s,n,d)) := by
  apply tendsto_finsetSum
  intro w _
  have a := F.tendsto_conditions K₀(p) s (ball_le_box le)
  have b := (F.Δ w).tendsto_conditions L₀(p) s (ball_le_box le)
  simpa only [ball_eq_lattice,Int.cast_natCast] using! (a.sub b).const_mul wt(w)

include le small avg h lower in
theorem step_bound : total(mix,s,n,d) ≤ (Fintype.card J:ℝ) * rate + charge := by
  refine le_of_tendsto' (price_limit mix p s D le) (fun c => ?_)
  exact weighted_defect p (c • s) capD(d) D small avg h lower

open GaussianModel.Definable
local notation "HC(" H "," A "," b ")" =>
  (LocalLogVolumeFamily.IsHadamardConst H (LocalLogVolumeFamily.localLattices H) A b)

theorem from_steps (c : ℝ)
    (test : ∀ {R : Type} [Fintype R] (P : Matrix R J (𝓞 K)) (z : J → Label)
      (T : Finset (HeightOneSpectrum (𝓞 K))) (m : ℕ) (d : R → ℕ), (∀ j, d j ≤ m) →
        F.countDefect T cols(main(F),z,m) (fun w => cols(loc(F,w),z,m)) P d ≤
        (Fintype.card J:ℝ)*c + P.hadamardSize)
    (U : J → F.model.steps) :
    HC(F,(box U),((Fintype.card J:ℝ)*c)) := by
  intro R _ v n d le
  choose z hz using fun j => F.steps_model.le (U j).2
  have a : F.trivialLattices.app (box U).sub = levels(main(F),z) := by
    simpa only [← hz] using F.trivialLattices_app_box z
  have b (w) : (F.localLattices w).app (box U).sub = levels(loc(F,w),z) :=
    ((Reduction.isLax _).map_box _).trans (by simp only [← hz,LocalLogVolumeFamily.localLattices_step]; rfl)
  apply Eventually.of_forall
  intro D
  simpa only [IntegralStructure.lattice,a,b] using! test v z D n d le

include small avg h lower in
theorem cheap_product (U : J → (mix).model.steps) :
    HC(mix,(box U),((Fintype.card J:ℝ)*rate)) := by
  apply from_steps mix rate _ U
  intro R _ v z T m d le
  exact step_bound v z T small avg h lower le

end HeightGeometry.Scales
