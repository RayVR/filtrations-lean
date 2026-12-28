import FixedResidueGrowth

/-!
# Which thresholds can a fixed residue exceed?

The nonnegative thresholds that a single centered point can
eventually exceed are exactly the sublinear ones. The point
can have arbitrarily small norm and infinite height.
Adding the residue gives one fixed sum of height zero,
chosen before the threshold.
For bounded depth one full period attains the sharp linear
bound on the orthogonal sphere.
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

theorem completion_data {x w u : X} (same : w ∔ x = u ∔ x) :
    ‖w‖ = ‖u‖ ∧ ⟪x,w⟫ = ⟪x,u⟫ ∧
      ∀ t : ℝ≥0, 1 ≤ t → w ∔ t • x = u ∔ t • x := by
  have norm := congrArg (fun y : X => dist y x) same
  simp only [dist_coneAdd_self] at norm
  have pair := congrArg (fun y : X => ⟪x,y⟫) same
  simp only [coneAdd_comm _ x,inner_self_coneAdd,add_right_inj] at pair
  refine ⟨norm,pair,?_⟩
  intro t le
  obtain ⟨s,rfl⟩ := exists_add_of_le le
  rw [← coneAdd_smul_coneAdd_smul,← coneAdd_smul_coneAdd_smul u,one_smul,same]

variable (X) in
theorem residue_criterion (v : V) {R : (SampleSpace → Unit → ZMod (v.p ^ 1))} (hr : Uniform R)
    {ε : ℝ} (pos : 0 < ε) :
    let x := info X R
    ∃ u : X, IsCentered u ∧ HeightLE u 0 ∧ ‖u‖ < ε ∧ ⟪x,u⟫ = 0 ∧
      HeightLE (u ∔ x) 0 ∧ (∀ t : ℝ≥0, contact v u x t = 0) ∧
      ∀ b : ℝ≥0 → ℝ, (∀ t, 0 ≤ b t) →
        (Tendsto (fun t : ℝ≥0 => b t / (t:ℝ)) atTop (𝓝 0) ↔
          ∃ w : X, IsCentered w ∧ ‖w‖ = ‖u‖ ∧ ⟪x,w⟫ = 0 ∧
            (∀ t : ℝ≥0, 1 ≤ t → w ∔ t • x = u ∔ t • x) ∧
            (∀ᶠ t : ℝ≥0 in atTop, b t < contact v w x t) ∧
            Tendsto (contact v w x) atTop atTop ∧
            Tendsto (fun t : ℝ≥0 => contact v w x t / (t:ℝ)) atTop (𝓝 0) ∧
            ∀ c, ¬ HeightLE w c) := by
  intro x
  have fin : IsFinitelySupported (0 : X) := ⟨∅,DependsOnVar.zero _⟩
  obtain ⟨u,cu,free,near,many⟩ :=
    fixed_residue_growth v hr fin (CatZeroCone.inner_zero_right _) pos
  have hu := free heightLE_zero
  have hx : HeightLE x 0 := heightLE_info_zero R
  rw [dist_comm,← CatZeroCone.norm_def] at near
  have zero : ⟪x,u⟫ = 0 := by
    obtain ⟨w,_,orth,_,eq,_⟩ := many (fun _ => 0) (by simp)
    exact (completion_data eq).2.1.symm.trans orth
  refine ⟨u,cu,hu,near,zero,by simpa using hu.coneAdd hx,?_,?_⟩
  · intro t
    have tx : HeightLE (t • x) 0 := by simpa using hx.smul t
    rw [contact,no_contact hu tx,sub_self,mul_zero]
  intro b nonneg
  constructor
  · intro slow
    obtain ⟨w,cw,orth,_,eq,high,lim,sub,inf⟩ := many b slow
    have data := completion_data eq
    exact ⟨w,cw,data.1,orth,data.2.2,high,lim,sub,inf⟩
  rintro ⟨w,_,_,_,_,high,_,lim,_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (.of_forall fun t => div_nonneg (nonneg t) t.coe_nonneg)
    (high.mono fun t gt => div_le_div_of_nonneg_right gt.le t.coe_nonneg)

theorem orthogonal_cap (v : V) (y x : X) (orth : ⟪x,y⟫ = 0)
    (nx : ‖x‖ ^ 2 = Real.log v.p) (ny : ‖y‖ ^ 2 ≤ Real.log v.p) (t : ℝ≥0) :
    contact v y x t ≤ v.normalizedLogNorm * ((t:ℝ) * Real.log v.p) := by
  have le : ‖y‖ ≤ ‖x‖ := (sq_le_sq₀ (CatZeroCone.norm_nonneg y)
    (CatZeroCone.norm_nonneg x)).mp (ny.trans_eq nx.symm)
  rw [contact,CatZeroCone.inner_smul_right,CatZeroCone.inner_comm y,orth,mul_zero,sub_zero]
  apply mul_le_mul_of_nonneg_left _ v.normalizedLogNorm_pos.le
  refine ((le_abs_self _).trans (v.pairing.abs_pair_le y (t • x))).trans ?_
  rw [one_mul,CatZeroCone.norm_smul,← nx,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left le (CatZeroCone.norm_nonneg x)) t.coe_nonneg

variable (X) in
theorem sharp_digit_window (v : V)
    {R T : SampleSpace → Unit → ZMod (v.p ^ 1)}
    (hr : Uniform R) (hu : Uniform T) (ind : Independent T R) {a : ℝ} (ha : 0 < a) :
    let B := boxRep (SplittingHoms.intCoordinates F Unit).basis (q := v.p ^ 1)
    let W := B ∘ R + (v.p ^ 1) • (B ∘ T)
    let f := fun _ : Unit => window 1 a (v.p * a)
    let C := SplittingHoms.intCoordinates F Unit
    let y := X.digitPoint f (C ∘ W)
    X.HasFullNorm f (C ∘ W) ∧ IsFinitelySupported y ∧ ⟪info X R,y⟫ = 0 ∧
      ‖y‖ ^ 2 = Real.log v.p ∧
      (∀ t : ℝ≥0, (t:ℝ) ≤ a → contact v y (info X R) t =
        v.normalizedLogNorm * ((t:ℝ) * Real.log v.p)) ∧
      ∀ c, HeightLE y c → v.normalizedLogNorm * (a * Real.log v.p) ≤ c := by
  intro B W f C y
  obtain ⟨full,norm,_,orth,same⟩ := digit_over_residue X v hr hu ind ha
  have fin : IsFinitelySupported y := dependsOnVar_digitPoint.isFinitelySupported full.dependsOnFinite
  have eq (t : ℝ≥0) (le : (t:ℝ) ≤ a) :
      contact v y (info X R) t = v.normalizedLogNorm * ((t:ℝ) * Real.log v.p) := by
    have pair : v.pairing.SamePairing (t • y) (t • info X R) := same t le
    rw [contact,← pair,self_ray,show ‖y‖ ^ 2 = _ from norm,CatZeroCone.inner_smul_right,
      CatZeroCone.inner_comm y,show ⟪info X R,y⟫ = 0 from orth,mul_zero,sub_zero]
  refine ⟨full,fin,orth,norm,eq,?_⟩
  intro c hc
  let t : ℝ≥0 := ⟨a,ha.le⟩
  have le : contact v y (info X R) t ≤ c := by
    simpa using contact_budget {v} (fun _ => t) hc (heightLE_info_zero R)
  exact (eq t le_rfl).symm.trans_le le

end JetGeometry
