import FrameMeasure

/-!
# How to read the random variance from a sequence of sites

Any infinite list of distinct sites of the same nonzero weight suffices.
The empirical second moment divided by the weight converges almost surely.
-/

noncomputable section
open NumberField Discrete Discrete.PartitionProfile MeasureTheory ProbabilityTheory
  Function Filter Topology
open scoped NNReal
namespace HeightGeometry.Frame
open Mixture FlatLaw
variable (ρ : ProbabilityMeasure ℝ≥0)
local notation "Samples" => (ℝ≥0 × (Site → ℝ))
local notation "μ(" ρ ")" => (Measure.prod (↑ρ : Measure ℝ≥0) SiteLaw.law)
local notation "lin(" ξ "," ω ")" => (Finsupp.linearCombination ℝ (Prod.snd ω) ξ)
local notation "scale(" ω ")" => (Real.sqrt (Prod.fst (ω : Samples):ℝ≥0))
local notation "q(" ξ ")" => (Real.sqrt (siteVariance ξ))
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
open Gaussian RankModule
local notation "Vec" => (Site →₀ ℝ)
local notation "Sites" => (Site → ℝ)
local notation "bit" => ((2,0) : Site)
local notation "std" => (Finsupp.single bit (Real.sqrt (Real.log 2))⁻¹)
variable {a : ℕ → Site} {q : ℝ≥0} (inj : Injective a) (size : ∀ i, SiteLaw.weight (a i) = q)
  (pos : 0 < q)
local notation "X(" i ")" => (fun ω : Sites => ω (a i))
local notation "γ" => (gaussianReal 0 q)

theorem gaussian_square :
    Integrable (fun z => z^2) γ ∧ (∫ z, z^2 ∂γ) = (q:ℝ) := by
  have i : MemLp id 2 γ := by simpa using memLp_id_gaussianReal (μ := 0) (v := q) 2
  have e := variance_fun_id_gaussianReal (μ := 0) (v := q)
  rw [variance_eq_integral (X := fun z => z) (by fun_prop),integral_id_gaussianReal] at e
  exact ⟨i.integrable_sq,by simpa only [sub_zero] using e⟩

def empirical (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, x i ^ 2

def varianceOf (q : ℝ≥0) (x : ℕ → ℝ) : ℝ≥0 :=
  (limsup (empirical x) atTop / q).toNNReal

theorem variance_measurable (q : ℝ≥0) : Measurable (varianceOf q) := by
  have m (n : ℕ) : Measurable (fun x => empirical x n) :=
    measurable_const.mul (Finset.measurable_sum (Finset.range n) fun i _ => (measurable_pi_apply i).pow_const 2)
  exact ((Measurable.limsup m).div_const _).real_toNNReal

include size in
theorem coord_law (i : ℕ) : IdentDistrib X(i) id SiteLaw.law γ := by
  refine ⟨(measurable_pi_apply _).aemeasurable,measurable_id.aemeasurable,?_⟩
  rw [SiteLaw.law,Measure.infinitePi_map_eval,Measure.map_id,size]

include inj size in
theorem site_limit : ∀ᵐ ω ∂SiteLaw.law,
    Tendsto (empirical (ω ∘ a)) atTop (𝓝 (q:ℝ)) := by
  have s : iIndepFun (fun (i : Site) (ω : Sites) => ω i) SiteLaw.law :=
    iIndepFun_infinitePi (P := fun i => gaussianReal 0 (SiteLaw.weight i))
      (X := fun _ => id) fun _ => measurable_id
  have h : iIndepFun (fun i => X(i)) SiteLaw.law := s.precomp inj
  have f := h.comp (fun _ (z : ℝ) => z^2) (fun _ => measurable_id.pow_const 2)
  have e (i : ℕ) := (coord_law size i).sq
  have eq : (∫ ω, (ω (a 0))^2 ∂SiteLaw.law) = (q:ℝ) :=
    (e 0).integral_eq.trans (gaussian_square (q := q)).2
  rw [← eq]
  exact strong_law_ae (μ := SiteLaw.law) (fun i (ω : Sites) => (ω (a i))^2)
    ((e 0).integrable_iff.mpr (gaussian_square (q := q)).1)
    (fun _ _ ij => f.indepFun ij) (fun i => (e i).trans (e 0).symm)

include inj size pos in
theorem sample_variance :
    (fun p : Samples => varianceOf q (rescale p ∘ a)) =ᵐ[μ(ρ)] Prod.fst := by
  have m : Measurable (fun p : Samples => varianceOf q (rescale p ∘ a)) :=
    (variance_measurable q).comp (Measurable.of_eval fun i =>
      (measurable_pi_apply (a i)).comp rescale_measurable)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun m measurable_fst)).mpr
  refine Eventually.of_forall fun v => ?_
  filter_upwards [site_limit inj size] with ω e
  have eq (n : ℕ) : empirical (rescale (v,ω) ∘ a) n = (v:ℝ) * empirical (ω ∘ a) n := by
    simp only [empirical,comp_apply,rescale,mul_pow,Real.sq_sqrt v.coe_nonneg,← Finset.mul_sum]
    exact mul_left_comm _ _ _
  have h := (e.const_mul (v:ℝ)).congr (fun n => (eq n).symm)
  change varianceOf q (rescale (v,ω) ∘ a) = v
  rw [varianceOf,h.limsup_eq,mul_div_cancel_right₀ _ (NNReal.coe_pos.mpr pos).ne',
    Real.toNNReal_coe]

include inj size pos in
theorem observed_variance :
    (rescaled ρ : Measure Sites).map (fun ω => varianceOf q (ω ∘ a)) = (ρ : Measure ℝ≥0) := by
  have m : Measurable (fun ω : Sites => varianceOf q (ω ∘ a)) :=
    (variance_measurable q).comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  change ((μ(ρ)).map rescale).map _ = _
  rw [Measure.map_map m rescale_measurable]
  erw [Measure.map_congr (sample_variance ρ inj size pos),
    Measure.map_fst_prod,measure_univ,one_smul]

end HeightGeometry.Frame
