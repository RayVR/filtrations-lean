import Spectrum

/-!
# Retractions to the cone of height zero

At a finite place the local pairing is superadditive
in its first argument on the cone of height zero.
Its gradient on that cone gives a retraction for each
positive depth. The four-point inequality controls the
distance between the images of two inputs.
-/

noncomputable section
open Discrete NumberField IsDedekindDomain CatZeroCone FiltrationCone ModP PartitionProfile
  CatZeroCone.Ultralimit Filter Topology
open scoped NNReal RealInnerProductSpace
namespace JetGeometry
variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
open HeightGeometry EntropyCone Function LatticeBox DigitProfile
local notation "V" => (HeightOneSpectrum (𝓞 F))
local notation "U" => (hyperfilter ℕ)
local notation "K₀" => (Set.ofPred (fun z : X => HeightLE z 0))
local notation "R₀" v:max t:max y:max =>
  gradientOn K₀ (fun z => BusemannPairing.pair (HeightOneSpectrum.pairing v) z (t • y) / ((t : ℝ≥0) : ℝ))
local notation "P₀" y:max => gradientOn K₀ (fun z => ⟪y,z⟫)

variable (X) in
theorem zero_subcone : IsSubcone K₀ := by
  refine ⟨closed_zero X,heightLE_zero,?_,?_⟩
  · intro c x hx
    change HeightLE x 0 at hx
    change HeightLE _ 0
    simpa using hx.smul c
  intro x hx y hy
  change HeightLE x 0 at hx
  change HeightLE y 0 at hy
  change HeightLE _ 0
  simpa using hx.coneAdd hy

theorem zero_superadditive (v : V) (y : X) {z w : X}
    (hz : HeightLE z 0) (hw : HeightLE w 0) :
    v.pairing.pair z y + v.pairing.pair w y ≤ v.pairing.pair (z ∔ w) y := by
  let T (u : X) := v.normalizedLogNorm * v.pairing.pair u y
  let G : ℝ≥0 := ⟨v.normalizedLogNorm * ‖y‖,
    mul_nonneg v.normalizedLogNorm_pos.le (CatZeroCone.norm_nonneg _)⟩
  have hT : IsLocalSum G T := ⟨{v},fun _ => y,by rw [Finset.sum_singleton]; exact le_rfl,by simp [T]⟩
  have law := lipschitzHeight_nonneg.trans ((HeightGeometry.sum hT hz hw) 0)
  apply le_of_mul_le_mul_left _ v.normalizedLogNorm_pos
  rw [mul_add]
  unfold T at law
  linarith only [law]

theorem nearest_zero_gradient (y : X) :
    IsGradientOn K₀ (fun z => ⟪y,z⟫) (P₀ y) :=
  (zero_subcone X).isGradientOn_gradientOn (by fun_prop)
    (inner_le_norm_mul_norm y) (fun c z => CatZeroCone.inner_smul_right c y z)
    (inner_add_inner_le y)

/-- Restrict the objective to the cone before taking the gradient.
Superadditivity is only required there. -/
theorem gradient_on_zero {f : X → ℝ} {C : ℝ} (cont : Continuous f)
    (bound : ∀ z, f z ≤ C * ‖z‖) (scale : ∀ (c : ℝ≥0) z, f (c • z) = c * f z)
    (add : ∀ z w, HeightLE z 0 → HeightLE w 0 → f z + f w ≤ f (z ∔ w)) :
    IsGradientOn K₀ f (gradientOn K₀ f) := by
  let := (zero_subcone X).catZeroCone
  let g (z : K₀) := f z.1
  have h : IsGradientOn Set.univ g (gradientOn Set.univ g) :=
    isSubcone_univ.isGradientOn_gradientOn (C := C) (cont.comp continuous_subtype_val)
      (fun z => bound z.1) (fun c z => scale c z.1) (fun z w => add _ _ z.2 w.2)
  have lift : IsGradientOn K₀ f (gradientOn Set.univ g).1 :=
    ⟨(gradientOn Set.univ g).2,fun z hz => h.le_inner ⟨z,hz⟩ trivial,h.norm_sq_le⟩
  rw [lift.gradientOn_eq]
  exact lift

theorem local_zero_gradient (v : V) (t : ℝ≥0) (y : X) :
    IsGradientOn K₀ (fun z => v.pairing.pair z (t • y) / (t:ℝ)) (R₀ v t y) := by
  apply gradient_on_zero (C := ‖t • y‖ / (t:ℝ))
  · exact (v.pairing.continuous_pair _).div_const _
  · intro z
    have h := (le_abs_self _).trans (v.pairing.abs_pair_le z (t • y))
    rw [one_mul] at h
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h t.coe_nonneg
  · intro c z
    rw [BusemannPairing.smul_left,mul_div_assoc]
  intro z w hz hw
  rw [← add_div]
  exact div_le_div_of_nonneg_right (zero_superadditive v _ hz hw) t.coe_nonneg

theorem local_zero_dist (v : V) {t : ℝ≥0} (ht : 0 < t) (y w : X) :
    dist (R₀ v t y) (R₀ v t w) ≤ dist y w := by
  apply (local_zero_gradient v t y).dist_le_of_lipschitz_sub (local_zero_gradient v t w)
    _ dist_nonneg
  have h := v.pairing.sub_sub_le (R₀ v t y) (R₀ v t w) (t • y) (t • w)
  rw [one_mul,dist_smul_smul] at h
  rw [← sub_div,← sub_div,← sub_div,div_le_iff₀ (NNReal.coe_pos.mpr ht)]
  linarith only [h]

theorem local_zero_norm (v : V) {t : ℝ≥0} (ht : 0 < t) (y : X) :
    ‖R₀ v t y‖ ≤ ‖y‖ := by
  apply (local_zero_gradient v t y).norm_le _ (CatZeroCone.norm_nonneg _)
  have h := (le_abs_self _).trans (v.pairing.abs_pair_le (R₀ v t y) (t • y))
  rw [one_mul,CatZeroCone.norm_smul] at h
  rw [div_le_iff₀ (NNReal.coe_pos.mpr ht)]
  linarith only [h]

theorem local_zero_period (v : V) {t : ℝ≥0} (ht : 0 < t) {x y : X} (hx : HeightLE x 0)
    (same : v.pairing.SamePairing (t • y) (t • x)) : R₀ v t y = x := by
  have h : IsGradientOn K₀ (fun z => v.pairing.pair z (t • y) / (t:ℝ)) x := by
    have formula (z : X) (hz : HeightLE z 0) :
        v.pairing.pair z (t • y) / (t:ℝ) = ⟪x,z⟫ := by
      have bound : contact v z x t ≤ 0 := by
        simpa using contact_budget {v} (fun _ => t) hz hx
      have exact : v.pairing.pair z (t • x) = ⟪z,t • x⟫ := by
        refine le_antisymm ?_ (v.pairing.inner_le_pairing ..)
        exact sub_nonpos.mp (nonpos_of_mul_nonpos_right bound v.normalizedLogNorm_pos)
      rw [same,exact,CatZeroCone.inner_smul_right,CatZeroCone.inner_comm z,
        mul_div_cancel_left₀ _ (NNReal.coe_pos.mpr ht).ne']
    exact ⟨hx,fun z hz => (formula z hz).le,(formula x hx).trans (CatZeroCone.inner_self x) |>.ge⟩
  exact h.gradientOn_eq

theorem local_zero_retract (v : V) {t : ℝ≥0} (ht : 0 < t) {x : X} (hx : HeightLE x 0) :
    R₀ v t x = x := local_zero_period v ht hx fun _ => rfl

theorem local_zero_compose (v w : V) {s : ℝ≥0} (hs : 0 < s) (t : ℝ≥0) (y : X) :
    R₀ v s (R₀ w t y) = R₀ w t y :=
  local_zero_retract v hs (local_zero_gradient w t y).mem

end JetGeometry
